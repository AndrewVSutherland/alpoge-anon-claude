module

public import P.EntropyEstimates.ScaleWindowEstimates.PairFilterLogUpdateCommData
public import P.EntropyEstimates.ScaleWindowEstimates.NeZeroBound
public import P.EntropyEstimates.ScaleWindowEstimates.IciInclusion
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionGe
public import P.EntropyEstimates.ScaleWindowEstimates.CoeffConditionFam
public import P.EntropyEstimates.ShiftedEntropyInequality.PadicAlgClMono
public import P.ResidueBoxFamilies.RationalPointProperty.ZsAct
public import P.ResidueBoxFamilies.UniformVariables.ActGt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.Filter.IccSubsetIciSelfIocSubsetIccSelfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter

theorem powLeQ_5 {x qInProof q : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q) {a b : ℕ} (hab : a ≤ b)
    (h : qInProof * x ^ b ≤ q) : qInProof * x ^ a ≤ q := by
  rcases le_total 0 qInProof with hR | hR
  · exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx hab) hR) h
  · have := pow_nonneg (zero_le_one.trans hx) a
    nlinarith

theorem finCasesMap : FamilyOperations.GcdCondition (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem powBoundInProof_718 {Θ T : ℝ} {c : ℕ} (hΘ : 100 ≤ Θ) (hc : 10000 ≤ c) (hT : Θ ^ c ≤ T) :
    Θ ^ 5 ≤ T ^ (1 / 2000 : ℝ) := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : (Θ ^ 5) ^ (2000 : ℕ) ≤ T := by
    rw [← pow_mul]; exact le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hT
  have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ ((2000 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h2
  convert h2 using 2; norm_num

theorem powBoundInProof_1615 {Θ : ℝ} (hΘ : 100 ≤ Θ) : Θ * (Θ + 1) * (1 + Θ ^ 2) ≤ Θ ^ 5 := by
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have h1 : Θ ≤ Θ ^ 4 := by simpa using pow_le_pow_right₀ hOneStrictBound_2 (show 1 ≤ 4 by norm_num)
  have h2 : Θ ^ 2 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have h3 : Θ ^ 3 ≤ Θ ^ 4 := pow_le_pow_right₀ hOneStrictBound_2 (by norm_num)
  have h4 : 4 * Θ ^ 4 ≤ Θ ^ 5 := by
    have e : Θ ^ 5 = Θ * Θ ^ 4 := by ring
    rw [e]; nlinarith [pow_pos (show (0 : ℝ) < Θ by linarith) 4]
  have e : Θ * (Θ + 1) * (1 + Θ ^ 2) = Θ ^ 4 + Θ ^ 3 + Θ ^ 2 + Θ := by ring
  rw [e]; linarith

theorem rpowNonnegLe (v : SpecAlgebraicClosureCarrier) : (padicIntDistinct v : ℝ) ≤ 4 := by
  cases v <;> norm_num [padicIntDistinct]

theorem mulBoundInProof_500 (sc : UltrafilterTendstoAtTopRepData) (hT : (2 : ℝ) ^ 243 ≤ sc.T) :
    20 * ResidueFamilyEstimates.oneInProof sc 2 ≤ ResidueFamilyEstimates.oneInProof sc 5 ∧ 100 / sc.T ≤ ResidueFamilyEstimates.oneInProof sc 5 := by
  have hT0Impl : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = sc.T ^ ((1 : ℝ) / 243) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := by rw [hx]; exact Real.rpow_nonneg hT0Impl.le _
  have hxTImpl : x ^ 243 = sc.T := by
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 243, ← Real.rpow_mul hT0Impl.le]; norm_num
  have hx2 : 2 ≤ x := by
    rcases lt_or_ge x 2 with hlt | h2
    · have h := pow_lt_pow_left₀ hlt hx0 (by norm_num : (243 : ℕ) ≠ 0)
      rw [hxTImpl] at h; linarith
    · exact h2
  have hValueNonneg_37 : 0 < x := by linarith
  have e5 : ResidueFamilyEstimates.oneInProof sc 5 = x⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [hx, ← Real.rpow_neg_one, ← Real.rpow_mul hT0Impl.le]; congr 1; norm_num
  have e2 : ResidueFamilyEstimates.oneInProof sc 2 = (x ^ 27)⁻¹ := by
    unfold ResidueFamilyEstimates.oneInProof
    rw [hx, ← Real.rpow_natCast (sc.T ^ ((1 : ℝ) / 243)) 27, ← Real.rpow_mul hT0Impl.le, ← Real.rpow_neg_one,
      ← Real.rpow_mul hT0Impl.le]; congr 1; norm_num
  constructor
  · rw [e5, e2, ← one_div, ← one_div, mul_one_div, div_le_div_iff₀ (by positivity) hValueNonneg_37]
    have memComplSingletonIff_7 : (2 : ℝ) ^ 26 ≤ x ^ 26 := pow_le_pow_left₀ (by norm_num) hx2 26
    have e : x ^ 27 = x * x ^ 26 := by ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_left memComplSingletonIff_7 hx0]
  · rw [e5, ← hxTImpl, div_le_iff₀ (by positivity)]
    have e : x ^ 243 = x * x ^ 242 := by ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ hValueNonneg_37.ne', one_mul]
    have hPowEqPowLePowLeft_49 : (2 : ℝ) ^ 242 ≤ x ^ 242 := pow_le_pow_left₀ (by norm_num) hx2 242
    have hmarkedImpl : (100 : ℝ) ≤ 2 ^ 242 := by norm_num
    linarith

theorem filterLePow {ϖ T G : ℝ} (hϖ : 1 ≤ ϖ) (hT : 1 ≤ T) (hG : 10 * ϖ * T ≤ G) :
    ∃ R' : ℕ, ϖ * G ^ 2 ≤ R' ∧ (R' : ℝ) ≤ G ^ 4 := by
  refine ⟨⌈ϖ * G ^ 2⌉₊, Nat.le_ceil _, ?_⟩
  have hValueNeZero_16 : (0 : ℝ) ≤ 10 * ϖ := by linarith
  have hPowEqLeTrans_13 : 10 * ϖ ≤ G := by
    have := mul_le_mul_of_nonneg_left hT hValueNeZero_16
    linarith
  have hG0Impl : (10 : ℝ) ≤ G := by linarith
  have h1 := Nat.ceil_lt_add_one (show 0 ≤ ϖ * G ^ 2 by positivity)
  have a1 : 10 * (ϖ * G ^ 2) ≤ G ^ 3 :=
    calc 10 * (ϖ * G ^ 2) = (10 * ϖ) * G ^ 2 := by ring
      _ ≤ G * G ^ 2 := mul_le_mul_of_nonneg_right hPowEqLeTrans_13 (sq_nonneg G)
      _ = G ^ 3 := by ring
  have a2 : (1000 : ℝ) ≤ G ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hG0Impl 3
    norm_num at this
    linarith
  have a3 : G ^ 3 ≤ G ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  linarith

end ArtinLSeries.Filter.IccSubsetIciSelfIocSubsetIccSelfTheory

namespace ArtinLSeries.Filter

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.ProjectiveLineCones ArtinLSeries.Filter.IccSubsetIciSelfIocSubsetIccSelfTheory

set_option maxHeartbeats 800000 in
theorem existsNeZeroMatrix_16 (hH : NeZeroMeasurableConditionCondition) : ∃ C c : ℕ, ∀ (w : ZeroFreeHalfPlane.PairMemDomUpperData) (sc : UltrafilterTendstoAtTopRepData) (g : TendstoFinsetSumCondition), padicAlgCl c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl hMap : ℕ),
      PairFilterLogUpdateCommData C c sc g ε Θ r κ m N ϖ i₀ kl hMap →
    ∀ 𝓔 : Finset (matrixInProof_2 κ m → ℤ), Function.Injective (matrixInProof_47 𝓔 N) →
    ∀ qInProof : ℝ, (∀ x α, |(matrixInProof_47 𝓔 N x α : ℝ)| ≤ qInProof) → Real.log qInProof ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
    ∀ (sc' : UltrafilterTendstoAtTopRepData) (g' : TendstoFinsetSumCondition), padicAlgCl c sc' g' → sc'.ω = sc.ω → sc'.T = sc.T → sc'.G = sc.G → g'.β = 10 * ϖ →
      2 * (1 - 3 / sc.T) ≤ Real.exp (g'.K * g'.η) → Real.exp (g'.K * g'.η) ≤ 2 * (1 - 1 / sc.T) →
    ∀ k : Fin (m + 1) → ℕ, UnivFilterCondition_2 ((g'.β * sc'.T) ^ c) (fun i => 2 ^ k i) →
      (∀ i, Real.log ((2 : ℝ) ^ k i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
      (∀ i, qInProof * (g'.β * sc'.T) ^ c ≤ (2 : ℝ) ^ k i) → (∀ i, sc'.n ≤ k i) →
    ∀ J : ∀ i, w.AtTopMeasureCondition sc' (2 ^ k i) (ZeroFreeHalfPlane.Cone.coneInProof_2 sc'.n ((Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))).indicator fun _ => (1 : ℝ≥0))),
      Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) 1)
        (FamImpl.smul (5 * m : ℝ≥0) (FamImpl.productSubmodules fun α : matrixInProof_2 κ m => (J α.2).toNeZeroSubmoduleZModDigitsData.toFamImpl))
        (MvPolynomialIsHomogeneousCondition (w := w) 𝓔 N ϖ R) (20 * ResidueFamilyEstimates.oneInProof sc' 5) := by
  obtain ⟨ch, hh⟩ := neZeroLeLast
  obtain ⟨cs, hs⟩ := GtIffLtRevTheory.coeffConditionGe
  obtain ⟨_, cn, hn⟩ := iciInclusion hH
  refine ⟨8, ch + cs + cn + 10300, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl hMap hLogLeZ 𝓔 hinj qInProof matrixInProof_955 hLogLePow_15 R hR1 _ sc' g' hEImpl _ hTT _ hβ' _ _ k hF hDepConditionIdentity
    hValueEqZero_15 _ J
  generalize hc : ch + cs + cn + 10300 = c at *
  have hΘ : (100 : ℝ) ≤ Θ := hLogLeZ.leTransLe
  have hOneStrictBound_2 : (1 : ℝ) ≤ Θ := by linarith
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := by linarith [sc.tEqLeSelfPowLe]
  have hPowBound_3 : Θ ^ c ≤ sc.T := hLogLeZ.hPowBound_7
  have hLeSelfPowIdentity_2 : Θ ^ c ≤ sc'.T := by rw [hTT]; exact hPowBound_3
  have hPowBound_72 : sc.T ^ c ≤ g.β := hE.logBound.2.2.2.1
  have hexpImpl : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.hValuePos_2.le; positivity)
  have hScEqBy_2 : 2 / 5 * g.β ≤ (ϖ : ℝ) := by
    rw [hLogLeZ.hExpIdentity]
    have := mul_le_mul_of_nonneg_left hexpImpl (by linarith [g.hValuePos] : (0 : ℝ) ≤ 2 / 5 * g.β)
    linarith
  have hT2Impl : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ coefficientNormInProof (by omega)
  have hValueNeZero_16 : 0 < (ϖ : ℝ) := by linarith [g.hValuePos]
  have hNNRealIdentity_11 : (0 : ℝ≥0) < ϖ := by exact_mod_cast hValueNeZero_16
  have hByIdentity_8 : sc.T ≤ ϖ := by
    have hmarkedImpl : 100 * sc.T ≤ sc.T ^ 2 := by nlinarith [sc.tEqLeSelfPowLe]
    linarith
  have hScIdentity_22 : sc'.T ≤ ϖ := by rw [hTT]; exact hByIdentity_8
  have hScEqHT : (1 : ℝ) ≤ sc'.T := by rw [hTT]; exact coefficientNormInProof
  have hm1 : 1 ≤ m := hLogLeZ.hOneLeM
  have hMBound_6 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hLogLeZ.hMLeR) hLogLeZ.r_le
  have hLe_51 : (κ : ℝ) ≤ Θ := hLogLeZ.realInProof_6
  have hOneStrictBound_5 : (1 : ℝ) ≤ ϖ := le_trans coefficientNormInProof hByIdentity_8
  have hLeTransIdentity_43 : 1 ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul hOneStrictBound_5 hScEqHT zero_le_one (by linarith)
    linarith
  have hScEqBy_20 : (ϖ : ℝ) ≤ g'.β * sc'.T := by
    rw [hβ']
    have := mul_le_mul_of_nonneg_left hScEqHT hValueNeZero_16.le
    linarith
  have hLogEqMulLeMulOfNonnegLeft : ∀ i, Real.log (((2 ^ k i : ℕ)) : ℝ) ≤ sc'.T ^ (1 / 1000 : ℝ) / 2 := by
    intro i; rw [hTT]; push_cast; exact hDepConditionIdentity i
  have hQR : ∀ i, qInProof * (g'.β * sc'.T) ^ c ≤ (((2 ^ k i : ℕ)) : ℝ) := by
    intro i; push_cast; exact hValueEqZero_15 i
  have hLe : ∀ i : Fin 3, Le (zMod_19 (𝓔 := 𝓔) (N := N) (Q := fun i => 2 ^ k i) (1 : ℤ))
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i)))
      (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N))) (4 * ResidueFamilyEstimates.oneInProof sc' 5) := by
    intro i
    have elimNode : artinLSeriesFilter_2 i = some (-1) ∨ artinLSeriesFilter_2 i = some (-2) ∨ artinLSeriesFilter_2 i = none := by
      fin_cases i <;> simp [artinLSeriesFilter_2]
    have differentiableOnEqExp : (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ sc'.T ^ (1 / 2000 : ℝ) := by
      have h5 := powBoundInProof_718 (c := c) hΘ (by omega) hLeSelfPowIdentity_2
      have hk0Impl : (0 : ℝ) ≤ κ * (m + 1) := by positivity
      have hA : (κ : ℝ) * (m + 1) * (1 + Real.log qInProof) ≤ (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hk0Impl
      have hB : (κ : ℝ) * (m + 1) * (1 + Θ ^ 2) ≤ Θ * (Θ + 1) * (1 + Θ ^ 2) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hLe_51 (by linarith) (by positivity) (by linarith)
      linarith [powBoundInProof_1615 hΘ]
    have hb : |((1 : ℤ) : ℝ)| * qInProof * (g'.β * sc'.T) ^ ch ≤ (((2 ^ k (Fin.last m) : ℕ)) : ℝ) := by
      rw [Int.cast_one, abs_one, one_mul]
      exact powLeQ_5 hLeTransIdentity_43 (Nat.cast_nonneg _) (by omega) (hQR _)
    have h := hh w sc' g' (hEImpl.mono (by omega)) 𝓔 qInProof matrixInProof_955 differentiableOnEqExp (fun i => 2 ^ k i)
      (hF.mono (pow_le_pow_right₀ hLeTransIdentity_43 (by omega))) hLogEqMulLeMulOfNonnegLeft 1 hb sc'.n
      (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η))) J (artinLSeriesFilter_2 i) elimNode
    exact FamilyOperations.actInProof (FamilyOperations.actSmul h (padicIntDistinct (artinLSeriesFilter_2 i)))
      (mul_le_mul_of_nonneg_right (rpowNonnegLe _) (valueNonneg_13 sc' 5))
  have hG1Impl : g'.β * sc'.T ≤ sc'.G := le_trans (le_self_pow₀ hLeTransIdentity_43 (by omega)) hEImpl.factorialBound
  rw [hβ'] at hG1Impl
  obtain ⟨R', hPowEqLeCeil, hHRIdentity⟩ := filterLePow hOneStrictBound_5 hScEqHT hG1Impl
  have rationalPoint_11 : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof_7 (κ := κ) J (artinLSeriesFilter_2 i)))
      (R' / ϖ) (ResidueFamilyEstimates.oneInProof sc' 2) := fun i =>
    hs w sc' g' (hEImpl.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hLeSelfPowIdentity_2) κ m hm1 hMBound_6 hLe_51
      ϖ R' hScIdentity_22 hPowEqLeCeil (fun i => 2 ^ k i) _ J (artinLSeriesFilter_2 i)
  have hyR : ∀ i : Fin 3, FamilyOperations.CoeffCondition_3 (FamImpl.smul (padicIntDistinct (artinLSeriesFilter_2 i)) (famInProof (w := w) m (artinLSeriesFilter_2 i) (matrixInProof_47 𝓔 N)))
      (R / ϖ) (ResidueFamilyEstimates.oneInProof sc' 2) := fun i =>
    BelowInProof.coeffConditionFam_3 (c := c) (by omega) hLogLeZ hinj matrixInProof_955 hLogLePow_15 hR1 hValueNeZero_16 hTT (artinLSeriesFilter_2 i)
  have hPolynomialMembership := FamilyOperations.actInProof_7 injectiveInProof_2 finCasesMap (by norm_num) hNNRealIdentity_11 hLe rationalPoint_11 hyR
  have h3 := FamilyOperations.actSmul hPolynomialMembership 3
  have valuationAlgebraMap_5 := hn w sc' g' (hEImpl.mono (by omega)) Θ hΘ (le_trans (pow_le_pow_right₀ hOneStrictBound_2 (by omega)) hLeSelfPowIdentity_2)
    κ m hm1 hMBound_6 hLe_51 ϖ R' hScIdentity_22 hScEqBy_20 hPowEqLeCeil hHRIdentity (fun i => 2 ^ k i)
    (hF.mono (pow_le_pow_right₀ hLeTransIdentity_43 (by omega))) hLogEqMulLeMulOfNonnegLeft (Set.Ioc g'.β (g'.β * Real.exp (g'.K * g'.η)))
    measurableSet_Ioc (by rw [hβ']; exact Set.Ioc_subset_Icc_self.trans Set.Icc_subset_Ici_self) J
  have hMulIdentity_420 : ((5 * m : ℕ) : ℝ≥0) = (5 * m : ℝ≥0) := by push_cast; ring
  rw [hMulIdentity_420] at valuationAlgebraMap_5
  have hfin := FamilyOperations.actInProof_3 h3 valuationAlgebraMap_5
  refine FamilyOperations.actInProof hfin ?_
  have hScIdentity_17 : (2 : ℝ) ^ 243 ≤ sc'.T :=
    calc (2 : ℝ) ^ 243 ≤ Θ ^ 243 := pow_le_pow_left₀ (by norm_num) (by linarith) 243
      _ ≤ Θ ^ c := pow_le_pow_right₀ hOneStrictBound_2 (by omega)
      _ ≤ sc'.T := hLeSelfPowIdentity_2
  obtain ⟨a, b⟩ := mulBoundInProof_500 sc' hScIdentity_17
  have hScIdentity_21 := analyticAtBound sc' 4
  have hmarkedImpl : 100 / (ϖ : ℝ) ≤ 100 / sc'.T := div_le_div_of_nonneg_left (by norm_num) (by linarith) hScIdentity_22
  push_cast
  linarith

end ArtinLSeries.Filter
