module

public import P.ResidueBoxFamilies.UniformVariables.AlgebraMapCondition
public import P.ResidueBoxFamilies.UniformVariables.FoundationsLemmas
public import P.ResidueBoxFamilies.FamilyOperations.Restrict
public import P.ResidueBoxFamilies.UniformVariables.ActGt
public import P.ResidueBoxFamilies.FamilyOperations.EquivArrowProdEquivProdArrow
public import P.ResidueBoxFamilies.BoxPlaceSplittings.Small

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory

open ZeroFreeHalfPlane ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction ArtinLSeries.FamilyOperations ArtinLSeries.ResidueFamilyEstimates

variable {w : ZeroFreeHalfPlane.PairMemDomUpperData} {sc : UltrafilterTendstoAtTopRepData} {σ : Type} [Fintype σ] [DecidableEq σ] {p : σ → ℕ → ℝ → ℝ≥0}

theorem mulBoundInProof_167 (hT : TendstoNhdsCondition sc) : 60 * √(sc.e * sc.T) ≤ oneInProof sc 1 := by
  have coefficientNormInProof : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hT0Impl : (0 : ℝ) < sc.T := by linarith
  have hIntegrableOn_3 : (3600 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (3600 : ℝ) ≤ 10 ^ 4) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hpowImpl : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_le coefficientNormInProof (show (1 : ℝ) ≤ 55 / 3 by norm_num)
    simpa using this
  have he : sc.e * sc.T ≤ sc.T ^ (-19 : ℝ) := by
    have h1 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
      rw [← Real.rpow_add_one (ne_of_gt hT0Impl)]; norm_num
    rw [h1]
    exact mul_le_mul_of_nonneg_right hT.2.2 (le_of_lt hT0Impl)
  have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) := by
    rw [← Real.rpow_add hT0Impl]; norm_num
  have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg (le_of_lt hT0Impl) _
  have key : 3600 * (sc.e * sc.T) ≤ sc.T ^ (-(2 / 3) : ℝ) := by
    rw [hsplit]
    calc 3600 * (sc.e * sc.T) ≤ 3600 * sc.T ^ (-19 : ℝ) := by linarith
      _ ≤ sc.T ^ (55 / 3 : ℝ) * sc.T ^ (-19 : ℝ) :=
        mul_le_mul_of_nonneg_right (hIntegrableOn_3.trans hpowImpl) hpos
  have relIndexInProof_2 : (60 : ℝ) = √3600 := by
    rw [show (3600 : ℝ) = 60 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq : √(sc.T ^ (-(2 / 3) : ℝ)) = sc.T ^ (-(1 / 3) : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hT0Impl)]; norm_num
  unfold oneInProof
  rw [relIndexInProof_2, ← Real.sqrt_mul (by norm_num), show (-((1 / 3 : ℝ) ^ 1)) = -(1 / 3) by norm_num, ← hsq]
  exact Real.sqrt_le_sqrt key

theorem matrixFam {a b : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (a α)) (J' : ∀ α, w.AtTopMeasureCondition sc (Q α) (b α)) {X : MixedSampleSpace → ∀ α, ZMod (Q α)}
    (hX : IsUniformLocal X) :
    |conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) -
             ∑ α, rangeIoi sc.n (a α) (b α)| ≤ 100 * sc.e * sc.T * Fintype.card σ := by
  classical
  have hXc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  have m1 : ∀ α, (J α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(J α).fix _ (hXc.1 α), (J α).mean _ (hXc.1 α)⟩
  have prodEqMul : ∀ α, (J' α).Y (fun o => X o α) ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (hXc.1 α), (J' α).mean _ (hXc.1 α)⟩
  have hip : conePairing ((FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) ((FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X) =
      ∑ α, conePairing ((J α).Y fun o => X o α) ((J' α).Y fun o => X o α) :=
    InvLeInvMulLtMulTheory.matrixIdentity_82 hXc.2 m1 prodEqMul
  rw [hip, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun α _ => PairMemDomUpperData.AtTopMeasureCondition.matrixLeDist_2 (w := w) (J := J α) (J' := J' α)
    (hX := hXc.1 α)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

theorem mulIdentity_458 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    rangeIoi n (c • a) (c • a) = (c : ℝ) ^ 2 * rangeIoi n a a := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem mulIdentity_498 (n : ℕ) (c : ℝ≥0) (a : ℕ → ℝ → ℝ≥0) :
    rangeIoi n a (c • a) = (c : ℝ) * rangeIoi n a a := by
  unfold rangeIoi
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem famGtCard_2 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (c : ℝ≥0) (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α))
    (J' : ∀ α, w.AtTopMeasureCondition sc (Q α) (c • p α)) :
    CondSuccCondition (FamImpl.smul c (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      ((1 + c) * (10 * √(sc.e * sc.T * Fintype.card σ))) := by
  intro X hX
  have h11Impl := abs_le.1 (matrixFam J J hX)
  have memComplSingletonIff_2 := abs_le.1 (matrixFam J' J' hX)
  have h12 := abs_le.1 (matrixFam J J' hX)
  simp only [mulIdentity_458, mulIdentity_498, ← Finset.mul_sum] at memComplSingletonIff_2 h12
  set x := (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X
  set z := (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X
  set G := ∑ α, rangeIoi sc.n (p α) (p α)
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have hc : (0 : ℝ) ≤ c := c.2
  have hd : dist (c • x) z ^ 2 ≤ (1 + (c : ℝ)) ^ 2 * E := by
    rw [integrableOnEqIoi, valuationIdentity_3, mul_pow, ← matrixEqPow, ← matrixEqPow, matrixIdentity_4]
    nlinarith [mul_le_mul_of_nonneg_left h11Impl.2 (sq_nonneg (c : ℝ)), mul_le_mul_of_nonneg_left h12.1 hc]
  have hE : √E = 10 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show E = 10 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), hE] at h
  exact h

theorem integrableOnGtIoi_14 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hf1 : ∀ μ, f μ ≤ 1) (hg1 : ∀ μ, g μ ≤ 1) {L : ℝ} (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < L) :
    IntegrableOn (fun μ => (f μ : ℝ) * g μ / μ) (Set.Ioi 0) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 L) :=
    (continuous_const.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine Integrable.mono' (g := (Set.Ioo 1 L).indicator fun _ => (1 : ℝ))
    (hI.integrable_indicator measurableSet_Ioo).integrableOn
    ((hf.coe_nnreal_real.mul hg.coe_nnreal_real).div measurable_id).aestronglyMeasurable
    (Filter.Eventually.of_forall fun μ => ?_)
  by_cases h0 : f μ = 0
  · simp only [h0, NNReal.coe_zero, zero_mul, zero_div, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) μ
  · obtain ⟨h1, h2⟩ := hs μ h0
    rw [Set.indicator_of_mem (show μ ∈ Set.Ioo 1 L from ⟨h1, h2⟩), Real.norm_eq_abs]
    have hf' : (f μ : ℝ) ≤ 1 := by exact_mod_cast hf1 μ
    have hg' : (g μ : ℝ) ≤ 1 := by exact_mod_cast hg1 μ
    have rEqZero : (0 : ℝ) ≤ f μ := (f μ).2
    have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
    rw [abs_of_nonneg (div_nonneg (mul_nonneg rEqZero hg0) (by linarith)), div_le_one (by linarith)]
    nlinarith

theorem addIdentity_348 (n : ℕ) {a b c : ℕ → ℝ → ℝ≥0}
    (ha : ∀ m, IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0))
    (hb : ∀ m, IntegrableOn (fun μ => (b m μ : ℝ) * c m μ / μ) (Set.Ioi 0)) :
    rangeIoi n (a + b) c = rangeIoi n a c + rangeIoi n b c := by
  unfold rangeIoi
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← MeasureTheory.integral_add (ha m) (hb m)]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem unfoldSumCongrEq (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : rangeIoi n a b = rangeIoi n b a := by
  unfold rangeIoi
  refine Finset.sum_congr rfl fun m _ => ?_
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only
  ring

theorem integrableOnGtIoi_17 {Q Q' : ℕ} [NeZero Q] [NeZero Q'] {a c : ℕ → ℝ → ℝ≥0}
    (J : w.AtTopMeasureCondition sc Q a) (J' : w.AtTopMeasureCondition sc Q' c) (m : ℕ) :
    IntegrableOn (fun μ => (a m μ : ℝ) * c m μ / μ) (Set.Ioi 0) :=
  integrableOnGtIoi_14 (J.of_applyInProof.1 m) (J'.of_applyInProof.1 m) (J.le_one m) (J'.le_one m) (J.supp m)

theorem famGtCard_5 {p' : σ → ℕ → ℝ → ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)]
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α)) (J' : ∀ α, w.AtTopMeasureCondition sc (Q α) (p' α))
    (labOfApply : ∀ α, w.AtTopMeasureCondition sc (Q α) ((p + p') α)) :
    CondSuccCondition (add (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl))
      (FamImpl.productSubmodules fun α => (labOfApply α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (30 * √(sc.e * sc.T * Fintype.card σ)) := by
  intro X hX
  have haaImpl := abs_le.1 (matrixFam J J hX)
  have hbbImpl := abs_le.1 (matrixFam J' J' hX)
  have hab := abs_le.1 (matrixFam J J' hX)
  have hss := abs_le.1 (matrixFam labOfApply labOfApply hX)
  have hsa := abs_le.1 (matrixFam labOfApply J hX)
  have hsbImpl := abs_le.1 (matrixFam labOfApply J' hX)
  have e1 : ∑ α, rangeIoi sc.n ((p + p') α) ((p + p') α) =
      ∑ α, rangeIoi sc.n ((p + p') α) (p α) + ∑ α, rangeIoi sc.n ((p + p') α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [unfoldSumCongrEq, unfoldSumCongrEq sc.n _ (p α), unfoldSumCongrEq sc.n _ (p' α)]
    exact addIdentity_348 sc.n (integrableOnGtIoi_17 (J α) (labOfApply α)) (integrableOnGtIoi_17 (J' α) (labOfApply α))
  have e2 : ∑ α, rangeIoi sc.n ((p + p') α) (p α) =
      ∑ α, rangeIoi sc.n (p α) (p α) + ∑ α, rangeIoi sc.n (p α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [unfoldSumCongrEq sc.n (p α) (p' α)]
    exact addIdentity_348 sc.n (integrableOnGtIoi_17 (J α) (J α)) (integrableOnGtIoi_17 (J' α) (J α))
  have e3Impl : ∑ α, rangeIoi sc.n ((p + p') α) (p' α) =
      ∑ α, rangeIoi sc.n (p α) (p' α) + ∑ α, rangeIoi sc.n (p' α) (p' α) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact addIdentity_348 sc.n (integrableOnGtIoi_17 (J α) (J' α)) (integrableOnGtIoi_17 (J' α) (J' α))
  set x := (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X
  set y := (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X
  set z := (FamImpl.productSubmodules fun α => (labOfApply α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y X
  set E := 100 * sc.e * sc.T * Fintype.card σ
  have prodMulDistribHprod := matrixBound z x y
  have hd : dist (x ⊞₂ y) z ^ 2 ≤ 9 * E := by
    rw [integrableOnEqIoi, powEqMatrix, ← matrixEqPow, ← matrixEqPow, ← matrixEqPow, matrixIdentity (x ⊞₂ y) z]
    linarith
  have hE : √(9 * E) = 30 * √(sc.e * sc.T * Fintype.card σ) := by
    rw [show 9 * E = 30 ^ 2 * (sc.e * sc.T * Fintype.card σ) by simp only [E]; ring, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have h := Real.sqrt_le_sqrt hd
  rw [Real.sqrt_sq dist_nonneg, hE] at h
  exact h

theorem univCardGtCard {θ : ℝ≥0} {Q : σ → ℕ} [∀ α, NeZero (Q α)] {E : ℝ} (hE : 0 ≤ E)
    (J : ∀ α, w.AtTopMeasureCondition sc (Q α) (p α)) (J' : ∀ α, w.AtTopMeasureCondition sc (Q α) (fun m μ => p α m μ - θ))
    (hCutEqMin : ∀ α, CondSuccCondition (univCard θ (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl) (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl E) :
    CondSuccCondition (univCard θ (FamImpl.productSubmodules fun α => (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl)) (FamImpl.productSubmodules fun α => (J' α).toNeZeroSubmoduleZModDigitsData.toFamImpl)
      (E * √(Fintype.card σ)) := by
  classical
  intro X hX
  have hXc := (iffCardSubmoduleIndep (E := fun α ω => X ω α)).1 hX
  rw [univCardEqFam θ _ X hX]
  set u : σ → w.A.M.F := fun α => (univCard θ (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).Y fun o => X o α
  set v : σ → w.A.M.F := fun α => (J' α).Y fun o => X o α
  have mu : ∀ α, u α ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(univCard θ (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).fix _ (hXc.1 α), (univCard θ (J α).toNeZeroSubmoduleZModDigitsData.toFamImpl).mean _ (hXc.1 α)⟩
  have mv : ∀ α, v α ∈ submoduleMatrix_14 w.A (fun o => X o α) :=
    fun α => ⟨(J' α).fix _ (hXc.1 α), (J' α).mean _ (hXc.1 α)⟩
  have hIdealGtElim := InvLeInvMulLtMulTheory.matrixIdentity_82 hXc.2 mu mu
  have hvv := InvLeInvMulLtMulTheory.matrixIdentity_82 hXc.2 mv mv
  have huv := InvLeInvMulLtMulTheory.matrixIdentity_82 hXc.2 mu mv
  have powNeZero : ∀ α, dist (u α) (v α) ≤ E := fun α => hCutEqMin α _ (hXc.1 α)
  have hsum : dist (boxSum Finset.univ u) (boxSum Finset.univ v) ^ 2 ≤ (E * √(Fintype.card σ)) ^ 2 := by
    rw [integrableOnEqIoi, ← matrixEqPow, ← matrixEqPow, hIdealGtElim, hvv, huv, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    have : ∀ α, conePairing (u α) (u α) + conePairing (v α) (v α) - 2 * conePairing (u α) (v α) ≤ E ^ 2 := fun α => by
      rw [matrixEqPow, matrixEqPow, ← integrableOnEqIoi]
      exact pow_le_pow_left₀ dist_nonneg (powNeZero α) 2
    calc ∑ α, conePairing (u α) (u α) + ∑ α, conePairing (v α) (v α) - 2 * ∑ α, conePairing (u α) (v α)
        = ∑ α, (conePairing (u α) (u α) + conePairing (v α) (v α) - 2 * conePairing (u α) (v α)) := by
          rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ ∑ _α : σ, E ^ 2 := Finset.sum_le_sum fun α _ => this α
      _ = E ^ 2 * Fintype.card σ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 hsum

theorem logPos_35 {T lo U : ℝ} {c₀ : ℕ} (hT : (10 : ℝ) ^ 5000 ≤ T) (hLoNonneg_2 : 0 ≤ lo)
    (hlo : lo + (c₀ + 30) * Real.log T ≤ U) {naturalInProof_63 : ℕ} (hOneBound_69 : 1 ≤ naturalInProof_63) (hQa : Real.log naturalInProof_63 ≤ U - 10 * Real.log T) :
    ∃ q' Q₀ : ℕ, 0 < q' ∧ q' ∣ Q₀ ∧ lo ≤ Real.log q' ∧ Real.log q' ≤ lo + 1 ∧ (q' : ℝ) * T ^ c₀ ≤ Q₀ ∧
      (naturalInProof_63 : ℝ) * T ^ 4 ≤ Q₀ ∧ Real.log Q₀ ≤ U - 5 * Real.log T := by
  have hT0Impl : (0 : ℝ) < T := lt_of_lt_of_le (by positivity) hT
  have coefficientNormInProof_3 : (5 : ℝ) ≤ T :=
    le_trans (le_trans (by norm_num : (5 : ℝ) ≤ 10 ^ 1) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT
  have hL0Impl : 0 ≤ Real.log T := Real.log_nonneg (le_trans (by norm_num) coefficientNormInProof_3)
  have hpowImpl : ∀ n : ℕ, T ^ n = Real.exp (n * Real.log T) := fun n => by
    rw [Real.exp_nat_mul, Real.exp_log hT0Impl]
  have he1 : 1 ≤ Real.exp lo := Real.one_le_exp hLoNonneg_2
  have hq1Impl : Real.exp lo ≤ (⌈Real.exp lo⌉₊ : ℝ) := Nat.le_ceil _
  have hq2Impl : (⌈Real.exp lo⌉₊ : ℝ) < Real.exp lo + 1 := Nat.ceil_lt_add_one (by positivity)
  set q' : ℕ := ⌈Real.exp lo⌉₊ with hq'
  have hq0Impl : (0 : ℝ) < q' := lt_of_lt_of_le (by norm_num) (he1.trans hq1Impl)
  have hCastPosIdentity : 0 < q' := by exact_mod_cast hq0Impl
  have logInProof_152 : lo ≤ Real.log q' := by
    rw [← Real.log_exp lo]; exact Real.log_le_log (Real.exp_pos lo) hq1Impl
  have hq3 : (q' : ℝ) ≤ 2 * Real.exp lo := by linarith
  have hLogIdentity_3 : Real.log q' ≤ lo + 1 := by
    have h2InProof_5 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have : (q' : ℝ) ≤ Real.exp (lo + 1) := by
      rw [Real.exp_add]; nlinarith [Real.exp_pos lo]
    calc Real.log q' ≤ Real.log (Real.exp (lo + 1)) := Real.log_le_log hq0Impl this
      _ = lo + 1 := Real.log_exp _
  set A : ℝ := (naturalInProof_63 : ℝ) * T ^ 4 + q' * T ^ c₀ with hA
  have isPreconnectedInProof_12 : 0 < T ^ c₀ := pow_pos hT0Impl _
  have hcoordEach_2 : 0 ≤ (naturalInProof_63 : ℝ) * T ^ 4 := by positivity
  have hA0Impl : 0 < A := by have := mul_pos hq0Impl isPreconnectedInProof_12; linarith
  have hk1Impl : A / q' ≤ (⌈A / q'⌉₊ : ℝ) := Nat.le_ceil _
  have hk2Impl : (⌈A / q'⌉₊ : ℝ) < A / q' + 1 := Nat.ceil_lt_add_one (by positivity)
  set k : ℕ := ⌈A / q'⌉₊ with hk
  have hQ1Impl : A ≤ (q' : ℝ) * k := by
    rw [div_le_iff₀ hq0Impl] at hk1Impl; linarith
  have hQ2Impl : (q' : ℝ) * k ≤ A + q' := by
    have := mul_lt_mul_of_pos_left hk2Impl hq0Impl
    rw [mul_add, mul_div_cancel₀ _ (ne_of_gt hq0Impl)] at this; linarith
  refine ⟨q', q' * k, hCastPosIdentity, dvd_mul_right _ _, logInProof_152, hLogIdentity_3, ?_, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; have := mul_pos hq0Impl isPreconnectedInProof_12; linarith
  · push_cast
    have hpos : (0 : ℝ) < q' * k := lt_of_lt_of_le hA0Impl hQ1Impl
    rw [Real.log_le_iff_le_exp hpos]
    have hIntegrableOn_2 : (0 : ℝ) < naturalInProof_63 := by exact_mod_cast hOneBound_69
    have hExpEqBy_108 : (naturalInProof_63 : ℝ) ≤ Real.exp (U - 10 * Real.log T) := by
      rw [← Real.exp_log hIntegrableOn_2]; exact Real.exp_le_exp.2 hQa
    have b1Impl : (naturalInProof_63 : ℝ) * T ^ 4 ≤ Real.exp (U - 6 * Real.log T) := by
      rw [hpowImpl 4, show U - 6 * Real.log T = (U - 10 * Real.log T) + (4 : ℕ) * Real.log T by push_cast; ring,
        Real.exp_add]
      exact mul_le_mul_of_nonneg_right hExpEqBy_108 (Real.exp_pos _).le
    have hc0 : (0 : ℝ) ≤ c₀ * Real.log T := by positivity
    have b2Impl : (q' : ℝ) * T ^ c₀ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      rw [hpowImpl c₀]
      calc (q' : ℝ) * Real.exp (c₀ * Real.log T) ≤ 2 * Real.exp lo * Real.exp (c₀ * Real.log T) :=
            mul_le_mul_of_nonneg_right hq3 (Real.exp_pos _).le
        _ = 2 * Real.exp (lo + c₀ * Real.log T) := by rw [Real.exp_add]; ring
        _ ≤ 2 * Real.exp (U - 30 * Real.log T) := by
            gcongr; linarith
    have b3Impl : (q' : ℝ) ≤ 2 * Real.exp (U - 30 * Real.log T) := by
      refine hq3.trans ?_
      gcongr; linarith
    have b4Impl : Real.exp (U - 30 * Real.log T) ≤ Real.exp (U - 6 * Real.log T) := by
      gcongr; linarith
    have pointSubmoduleLePow : Real.exp (U - 5 * Real.log T) = T * Real.exp (U - 6 * Real.log T) := by
      rw [show U - 5 * Real.log T = Real.log T + (U - 6 * Real.log T) by ring, Real.exp_add, Real.exp_log hT0Impl]
    rw [pointSubmoduleLePow]
    have hE0 : 0 ≤ Real.exp (U - 6 * Real.log T) := (Real.exp_pos _).le
    have h5 : (q' : ℝ) * k ≤ 5 * Real.exp (U - 6 * Real.log T) := by linarith
    nlinarith [mul_le_mul_of_nonneg_right coefficientNormInProof_3 hE0]


theorem powLeLog_9 {x T : ℝ} (hx : 1 ≤ x) (hT : 1 ≤ T) (k : ℕ) :
    x * T ^ k ≤ (⌈x * T ^ k⌉₊ : ℝ) ∧ Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log x + k * Real.log T + 1 := by
  have hy1 : 1 ≤ x * T ^ k := one_le_mul_of_one_le_of_one_le hx (one_le_pow₀ hT)
  have hy0 : 0 < x * T ^ k := by linarith
  refine ⟨Nat.le_ceil _, ?_⟩
  have hc : (⌈x * T ^ k⌉₊ : ℝ) ≤ 2 * (x * T ^ k) := by
    have := Nat.ceil_lt_add_one (le_of_lt hy0); linarith
  have hcpos : (0 : ℝ) < ⌈x * T ^ k⌉₊ := lt_of_lt_of_le hy0 (Nat.le_ceil _)
  calc Real.log (⌈x * T ^ k⌉₊ : ℝ) ≤ Real.log (2 * (x * T ^ k)) := Real.log_le_log hcpos hc
    _ = Real.log 2 + (Real.log x + k * Real.log T) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hy0), Real.log_mul (by linarith) (by positivity), Real.log_pow]
    _ ≤ Real.log x + k * Real.log T + 1 := by
        have := Real.log_two_lt_d9; linarith

end ArtinLSeries.RpowAddOneIooSubsetIccSelfTheory
