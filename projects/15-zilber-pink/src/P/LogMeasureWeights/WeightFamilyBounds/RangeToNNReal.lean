module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamLamData
public import P.ResidueConePoints.ProfileLinks.PowLeRange
public import P.LogMeasureWeights.InterlacedWeightRecursion.ToNNRealEqLam
public import P.LogMeasureWeights.WeightFamilyBounds.GamLeCard
public import P.LogMeasureWeights.InterlacedWeightRecursion.MeasurePrimeIdentity
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZMod

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction IsCompleteCAT0 BinaryForms ZeroFreeHalfPlane.Cone ZeroFreeHalfPlane.ToNNRealZeroKPosTheory ZeroFreeHalfPlane.AeOfAllMinLtIffTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} (IsSymmSubCondition : PrimePowerFiltrationSystem D)

def rangeToNNReal_2 (N : Finset (OnePoint (ZMod p))) (t lam e : ℝ) (om : ℕ → ℝ → ℝ≥0) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, ∫ μ in windowRange p,
    (1 / 2 : ℝ) * (((toNNRealInProof_5 N (fun _ i ν => t.toNNReal * (lamInProof_8 t lam e om n i ν - lamInProof_7 t lam e om n i ν)) m μ : ℝ)) ^ 2 -
      ((toNNRealMin N (fun _ i ν => t.toNNReal * (lamInProof_8 t lam e om n i ν - lamInProof_7 t lam e om n i ν)) m μ : ℝ)) ^ 2) ∂logMeasure p

theorem matrixCondition_28 {n : ℕ} (E₁ E₂ : MixedSampleSpace → ZMod (p ^ n)) (w : OnePoint (ZMod p)) :
    MatrixCondition_2 E₁ E₂ w (onePointZMod E₁ E₂ w) (onePointZMod_2 E₁ E₂ w) := by
  induction w using OnePoint.rec with
  | infty =>
    refine ⟨!![0, 1; 1, 0], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [onePointZMod, natDegreeNeEval, Fin.sum_univ_two]
    · funext ω
      simp [onePointZMod_2, natDegreeNeEval, Fin.sum_univ_two]
  | coe s =>
    refine ⟨!![1, (s.val : ZMod (p ^ n)); 0, 1], ?_, ?_, ?_, 1, fun ω => by simp⟩
    · simp [Matrix.det_fin_two]
    · funext ω
      simp [onePointZMod, natDegreeNeEval, Fin.sum_univ_two]
    · funext ω
      simp [onePointZMod_2, natDegreeNeEval, Fin.sum_univ_two]

theorem measurableCondition_52 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (c : ℝ≥0) : MeasurableCondition n (c • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hB m μ) (by positivity)
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hd m μ) (by positivity)
  · rw [Pi.smul_apply, hz m hm', _root_.smul_zero]

theorem unfoldSumCongrEq_4 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : cardEqT p n a b = cardEqT p n b a := by
  unfold cardEqT
  exact Finset.sum_congr rfl fun i _ => IntegralConstIntegralMonoOfNonnegTheory.measurePrimeIdentity_6 fun μ _ => mul_comm _ _

theorem addIdentity_166 {n : ℕ} {a b c : ℕ → ℝ → ℝ≥0} (ha : MeasurableCondition n a) (hb : MeasurableCondition n b) (hc : MeasurableCondition n c) :
    cardEqT p n (fun i μ => a i μ + b i μ) c = cardEqT p n a c + cardEqT p n b c := by
  unfold cardEqT
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨MatrixFrameConeData, hOneLePow⟩ := ha.2.1
  obtain ⟨BbImpl, hBBound_6⟩ := hb.2.1
  obtain ⟨Bc, hBc⟩ := hc.2.1
  exact IntegralConstIntegralMonoOfNonnegTheory.measurePrimeIdentity_14 (ha.1 i) ⟨MatrixFrameConeData, fun μ => hOneLePow i μ⟩ (hb.1 i) ⟨BbImpl, fun μ => hBBound_6 i μ⟩ (hc.1 i)
    ⟨Bc, fun μ => hBc i μ⟩

theorem measurePrimeIdentity_23 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B) (hg : Measurable g)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) (hgf : ∀ μ ∈ windowRange p, g μ ≤ f μ) :
    weightInner p (ZeroFreeHalfPlane.aevalEqRange p f) (ZeroFreeHalfPlane.aevalEqRange p f) + weightInner p (ZeroFreeHalfPlane.aevalEqRange p g) (ZeroFreeHalfPlane.aevalEqRange p g) =
      weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f + g)) (ZeroFreeHalfPlane.aevalEqRange p (f + g)) / 2 + weightInner p (ZeroFreeHalfPlane.aevalEqRange p (f - g)) (ZeroFreeHalfPlane.aevalEqRange p (f - g)) / 2 := by
  obtain ⟨FInProof, hBf⟩ := hfb
  obtain ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩ := hgb
  have psImpl :=
    ZeroFreeHalfPlane.Cone.filterInProof_7 (p := p) (hf.add hg) ⟨FInProof + KerIsOfFinAddOrderRangeKerData, fun μ => add_le_add (hBf μ) (hBg μ)⟩
  have pd := ZeroFreeHalfPlane.Cone.filterInProof_7 (p := p) (hf.sub hg) ⟨FInProof, fun μ => tsub_le_self.trans (hBf μ)⟩
  have pf := ZeroFreeHalfPlane.Cone.filterInProof_7 (p := p) hf ⟨FInProof, hBf⟩
  have subringInProof_22 := ZeroFreeHalfPlane.Cone.filterInProof_7 (p := p) hg ⟨KerIsOfFinAddOrderRangeKerData, hBg⟩
  unfold weightInner
  rw [← integral_add (ZeroFreeHalfPlane.Cone.integrableGtMeasure pf.1 pf.1) (ZeroFreeHalfPlane.Cone.integrableGtMeasure subringInProof_22.1 subringInProof_22.1), ← integral_div, ← integral_div,
    ← integral_add ((ZeroFreeHalfPlane.Cone.integrableGtMeasure psImpl.1 psImpl.1).div_const 2) ((ZeroFreeHalfPlane.Cone.integrableGtMeasure pd.1 pd.1).div_const 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  simp only [ZeroFreeHalfPlane.aevalEqRange]
  by_cases hμ : μ ∈ windowRange p
  · simp only [Set.indicator_of_mem hμ, Pi.add_apply, Pi.sub_apply, NNReal.coe_add, NNReal.coe_sub (hgf μ hμ)]
    ring
  · simp [Set.indicator_of_notMem hμ]

theorem submoduleBound_8 (hW : IooCondition) {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om)
    {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (hinf : (OnePoint.infty : OnePoint (ZMod p)) ∉ N) {M : ℝ} (hM : 1 ≤ M)
    (lamInProof_93 : cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (w : MonotoneCharZeroCondition p W.M) (hw : w.MatrixSubmonoidEndCondition) :
    ∑ v ∈ N, (submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v)
        (t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 v) w - t * conePairing T.β.η w) - w.ringHomEqSupport ≤
      radius w ^ 2 / 2 + (1 / 2) * (lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) +
        cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) + rangeToNNReal_2 N t lam e om n + 10 * lam ^ 2 * M * ε₁) := by
  classical
  have ht := h.valuePos_5
  have hLamNonneg_2 : 0 ≤ lam := by rw [h.univIdentity]; positivity
  have hLamIdentity_10 : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hLamNonneg_2
  have hLamEqToNNReal : lam.toNNReal = (k : ℝ≥0) * t.toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, hLamIdentity_10, Real.coe_toNNReal _ ht.le, h.univIdentity]
    simp
  obtain ⟨hpS, hqS, hAddLeX, hExpEqTransLe⟩ := measurableConditionLam h
  have hPowEqLtTwoPowSelf : MeasurableCondition n (toNNRealLam t lam e om) := (measurableConditionToNNReal h).1
  have hAlgebraMapEqHb : MeasurableCondition n (toNNRealInProof_7 e om) := (measurableConditionToNNReal h).2
  have hpos : ∀ μ ∈ windowRange p, 0 < μ := fun μ hμ => one_pos.trans (oneStrictBound hW hμ).1
  have hint : ∀ i, ∀ μ ∈ windowRange p, lamInProof_7 t lam e om n i μ ≤ lamInProof_8 t lam e om n i μ ∧
      lamInProof_8 t lam e om n (i + 1) μ ≤ lamInProof_7 t lam e om n i μ := fun i μ hμ => (lamBound_6 h i (hpos μ hμ)).2.1
  have hinv : ∀ v, Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) (onePointEmbedding (K := PrimeFieldClosure p) p v) = v :=
    fun v => Function.leftInverse_invFun (onePointEmbedding (K := PrimeFieldClosure p) p).injective v
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => t.toNNReal • labSpanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (lamInProof_7 t lam e om n) submoduleZMod_135 submoduleZMod_136 v with hz
  have H := submonoidEnd_4 N z
  have hdegImpl : ∑ v ∈ N, (submonoidEnd.isIntegralToSubring (onePointEmbedding (K := PrimeFieldClosure p) p v) (z v) w - t * conePairing T.β.η w) - w.ringHomEqSupport =
      submonoidEnd.TotalDegreeTopCondition (N.map (onePointEmbedding (K := PrimeFieldClosure p) p)) (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) w -
        lam * conePairing w T.β.η := by
    rw [submonoidEnd.TotalDegreeTopCondition, Finset.sum_map, Finset.sum_sub_distrib, Finset.sum_const, hN, nsmul_eq_mul, matrixIdentity T.β.η w]
    simp only [hinv]
    linear_combination (conePairing w T.β.η) * h.univIdentity
  rw [hdegImpl]
  have h1 := H.le w hw
  have h2 := matrixLeDist w (subfieldInvFun N z) (lam.toNNReal • T.β.η)
  rw [RadialMetricAction.matrixIdentity_2, hLamIdentity_10] at h2
  have hd := integrableOnEqIoi (subfieldInvFun N z) (lam.toNNReal • T.β.η)
  rw [valuationIdentity_3, RadialMetricAction.matrixIdentity_2, hLamIdentity_10] at hd
  have hframe : ∀ u, MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 u (onePointZMod submoduleZMod_135 submoduleZMod_136 u) (onePointZMod_2 submoduleZMod_135 submoduleZMod_136 u) := matrixCondition_28 submoduleZMod_135 submoduleZMod_136
  have hzf : (fun v => z (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) = fun v => t.toNNReal •
      (spanRange IsSymmSubCondition n (lamInProof_8 t lam e om n) (onePointZMod submoduleZMod_135 submoduleZMod_136 (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v)) ⊞₂
        spanRange IsSymmSubCondition n (lamInProof_7 t lam e om n) (onePointZMod_2 submoduleZMod_135 submoduleZMod_136 (Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v))) := by
    funext v
    simp only [hz]
    rw [spanRangeIdentity_6 IsSymmSubCondition hAddLeX hExpEqTransLe hint toNNRealInProof_27 (hframe _)]
  have hnew := T.hCardIdentity_3 N hNN hN (onePointZMod submoduleZMod_135 submoduleZMod_136) (onePointZMod_2 submoduleZMod_135 submoduleZMod_136)
    (fun v _ => hframe v)
  have hValuationIdentity_6 := H.le T.β.η T.β.transNeENNReal
  rw [hzf] at hValuationIdentity_6
  rw [matrixIdentity T.β.η] at hValuationIdentity_6

  have ha : ∀ _v : OnePoint (ZMod p), MeasurableCondition n (t.toNNReal • lamInProof_8 t lam e om n) :=
    fun _ => measurableCondition_52 hAddLeX _
  have hc : ∀ _v : OnePoint (ZMod p), MeasurableCondition n (t.toNNReal • lamInProof_7 t lam e om n) :=
    fun _ => measurableCondition_52 hExpEqTransLe _
  have hac : ∀ (_v : OnePoint (ZMod p)) i, ∀ μ ∈ windowRange p,
      (t.toNNReal • lamInProof_7 t lam e om n) i μ ≤ (t.toNNReal • lamInProof_8 t lam e om n) i μ ∧
        (t.toNNReal • lamInProof_8 t lam e om n) (i + 1) μ ≤ (t.toNNReal • lamInProof_7 t lam e om n) i μ := by
    intro _ i μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left (hint i μ hμ).1 (by positivity),
      mul_le_mul_of_nonneg_left (hint i μ hμ).2 (by positivity)⟩
  have hupImpl := powLeRange IsSymmSubCondition (N := N) (a := fun _ => t.toNNReal • lamInProof_8 t lam e om n)
    (c := fun _ => t.toNNReal • lamInProof_7 t lam e om n) ha hc (fun v i μ hμ => (hac v i μ hμ).1) toNNRealInProof_27
    (Z := fun _ : MixedSampleSpace => ()) (AbsSubLeExpectEqSumDivCardTheory.indepGt toNNRealInProof_27.1) (y := fun _ => 0) (fun _ _ => fun g _ => valueEqZero_4 g)
    OnePoint.infty
  have hlab : (fun v => labSpanRange IsSymmSubCondition n ((fun _ => t.toNNReal • lamInProof_8 t lam e om n) v)
      ((fun _ => t.toNNReal • lamInProof_7 t lam e om n) v) submoduleZMod_135 submoduleZMod_136 v ⊞₂ (fun _ => (0 : W.M.F)) v) = z := by
    funext v
    simp only [boxEqTop, hz]
    exact ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.labComputableGtEq IsSymmSubCondition hAddLeX hExpEqTransLe _ toNNRealInProof_27 v
  rw [hlab, ← subfieldSubmoduleIdentity N z, submonoidEnd.matrixIdentityMatrixEq, OnePointMeasurableRealToNNRealTheory.valueEqZero_38, valueEqZero_8,
    ← addEqRange_2 hW ha hc hac] at hupImpl

  have hdiff : ((fun _ => t.toNNReal • lamInProof_8 t lam e om n) - fun _ => t.toNNReal • lamInProof_7 t lam e om n) =
      fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * lamInProof_8 t lam e om n i ν - t.toNNReal * lamInProof_7 t lam e om n i ν := by
    funext v i ν
    rfl
  have hErrBound : rangeToNNReal p n N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n) =
      rangeToNNReal_2 N t lam e om n := by
    have hd' : ((fun _ => t.toNNReal • lamInProof_8 t lam e om n) - fun _ => t.toNNReal • lamInProof_7 t lam e om n) =
        fun (_ : OnePoint (ZMod p)) i ν => t.toNNReal * (lamInProof_8 t lam e om n i ν - lamInProof_7 t lam e om n i ν) := by
      rw [hdiff]
      funext v i ν
      rw [mul_tsub]
    unfold rangeToNNReal rangeToNNReal_2
    rw [hd', Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← integral_const_mul]

  have hA := measurableCondition_6 (N := N) hW ha hc hac
  have hC := measurableCondition_5 (N := N) hW ha hc hac
  have hCA := addBound_50 (N := N) hW ha hc hac
  have hsum := addEqSum_3 (N := N) ha hc hac
  have hsub := subIdentity_69 (N := N) ha hc hac
  have transvectionInProof_6 : cardEqT p n (coneInProof_8 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n)) (coneInProof_8 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n)) + cardEqT p n (coneInProof_7 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n)) (coneInProof_7 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n)) =
      lam ^ 2 * (cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ)
          (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) +
        cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ)) := by
    rw [← lamIdentity_9 hW h]
    simp only [cardEqT]
    rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    obtain ⟨fMemTop, hBA⟩ := hA.2.1
    obtain ⟨PrimeMatrixCondition, hBC⟩ := hC.2.1
    rw [measurePrimeIdentity_23 (hA.1 m) ⟨fMemTop, fun μ => hBA m μ⟩ (hC.1 m) ⟨PrimeMatrixCondition, fun μ => hBC m μ⟩
      fun μ hμ => (hCA m μ hμ).1]
    congr 1
    · congr 1
      refine IntegralConstIntegralMonoOfNonnegTheory.measurePrimeIdentity_6 fun μ hμ => ?_
      have e1 : (coneInProof_8 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n) m + coneInProof_7 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n) m) μ = lam.toNNReal * (lamInProof_8 t lam e om n m μ + lamInProof_7 t lam e om n m μ) := by
        rw [Pi.add_apply, hsum m μ hμ]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_const, hN, nsmul_eq_mul, hLamEqToNNReal]
        ring
      rw [e1]
    · congr 1
      refine IntegralConstIntegralMonoOfNonnegTheory.measurePrimeIdentity_6 fun μ hμ => ?_
      have e2 : (coneInProof_8 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n) m - coneInProof_7 N (fun _ => t.toNNReal • lamInProof_8 t lam e om n) (fun _ => t.toNNReal • lamInProof_7 t lam e om n) m) μ = lamToNNReal_2 t lam e om n m μ := by
        rw [Pi.sub_apply, hsub m μ hμ, hdiff]
        exact toNNRealEqLam hW h N hN m (Finset.mem_range.1 hm) hμ
      rw [e2]
  rw [transvectionInProof_6, hErrBound] at hupImpl

  have hQ := ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.powEqAdd IsSymmSubCondition hpS hqS toNNRealInProof_27 OnePoint.infty
  have hPowBound_87 : radius T.β.η ≤ ε₁ + radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 OnePoint.infty) := by
    rw [← submonoidEnd.matrixIdentityMatrixEq T.β.η (onePointEmbedding (K := PrimeFieldClosure p) p OnePoint.infty)]
    have h3 := dist_triangle (T.β.η.ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p OnePoint.infty))
      (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 OnePoint.infty) 0
    have h4 := T.β.hDistBound_2 OnePoint.infty
    show dist _ 0 ≤ ε₁ + dist _ 0
    linarith
  have hx0 := valueNonneg (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 OnePoint.infty)
  have hy0 := valueNonneg T.β.η
  have hAevalEqRange : radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 OnePoint.infty) ≤ M := by
    nlinarith
  have hy2 : radius T.β.η ^ 2 ≤ (ε₁ + radius (labSpanRange IsSymmSubCondition n (pS t lam e om n) (lamInProof_6 t lam e om n) submoduleZMod_135 submoduleZMod_136 OnePoint.infty)) ^ 2 :=
    pow_le_pow_left₀ hy0 hPowBound_87 2
  have hPowIdentity_66 : radius T.β.η ^ 2 ≤ cardEqT p n (pS t lam e om n) (pS t lam e om n) +
      cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n) + 3 * M * ε₁ := by
    nlinarith [mul_le_mul_of_nonneg_left hAevalEqRange hε₀, mul_le_mul_of_nonneg_left hε₁ hε₀]
  have hpb := ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.measurableConditionGtAdd hpS hPowEqLtTwoPowSelf
  have hqb := ZeroFreeHalfPlane.Cone.MvPolynomialPolynomialConstBallData.measurableConditionGtAdd hqS hAlgebraMapEqHb
  have g1 : cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) = cardEqT p n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) +
      cardEqT p n (toNNRealLam t lam e om) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) :=
    addIdentity_166 (p := p) hpS hPowEqLtTwoPowSelf hpb
  have g2 := addIdentity_166 (p := p) hpS hPowEqLtTwoPowSelf hpS
  have continuousLinearMapInProof := addIdentity_166 (p := p) hpS hPowEqLtTwoPowSelf hPowEqLtTwoPowSelf
  have subgroupInProof_2 : cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) = cardEqT p n (lamInProof_6 t lam e om n) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) +
      cardEqT p n (toNNRealInProof_7 e om) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) :=
    addIdentity_166 (p := p) hqS hAlgebraMapEqHb hqb
  have decayLog := addIdentity_166 (p := p) hqS hAlgebraMapEqHb hqS
  have liftExistsNatGe := addIdentity_166 (p := p) hqS hAlgebraMapEqHb hAlgebraMapEqHb
  have s1 := unfoldSumCongrEq_4 (p := p) n (pS t lam e om n) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ)
  have s2 := unfoldSumCongrEq_4 (p := p) n (toNNRealLam t lam e om) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ)
  have s3Impl := unfoldSumCongrEq_4 (p := p) n (pS t lam e om n) (toNNRealLam t lam e om)
  have s4Impl := unfoldSumCongrEq_4 (p := p) n (lamInProof_6 t lam e om n) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ)
  have cardGt := unfoldSumCongrEq_4 (p := p) n (toNNRealInProof_7 e om) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ)
  have synthInstanceCheckSynthOrder := unfoldSumCongrEq_4 (p := p) n (lamInProof_6 t lam e om n) (toNNRealInProof_7 e om)
  have hip := hnew.trans hValuationIdentity_6
  have hLamIdentity_25 : 0 ≤ lam ^ 2 := sq_nonneg lam
  have k1Impl := mul_le_mul_of_nonneg_left hPowIdentity_66 hLamIdentity_25
  have k2Impl := mul_le_mul_of_nonneg_left hip (by positivity : (0 : ℝ) ≤ 2 * lam)
  have k3 : lam ^ 2 * ε₁ ≤ lam ^ 2 * (M * ε₁) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hε₀ hM) hLamIdentity_25
  have k4 : 0 ≤ lam ^ 2 * M * ε₁ := mul_nonneg (mul_nonneg hLamIdentity_25 (by linarith)) hε₀
  have key : cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) +
      cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) - 2 * (cardEqT p n (fun i μ => pS t lam e om n i μ + toNNRealLam t lam e om i μ) (pS t lam e om n) + cardEqT p n (fun i μ => lamInProof_6 t lam e om n i μ + toNNRealInProof_7 e om i μ) (lamInProof_6 t lam e om n)) + (cardEqT p n (pS t lam e om n) (pS t lam e om n) + cardEqT p n (lamInProof_6 t lam e om n) (lamInProof_6 t lam e om n)) = (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) := by
    linarith
  have hDistLeLam : dist (subfieldInvFun N z) (lam.toNNReal • T.β.η) ^ 2 ≤ lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) +
      cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om)) + rangeToNNReal_2 N t lam e om n + 10 * lam ^ 2 * M * ε₁ := by
    rw [hd]
    linear_combination hupImpl + k1Impl + k2Impl + 2 * k3 + 5 * k4 + lam ^ 2 * key
  linear_combination h1 + h2 + (1 / 2 : ℝ) * sq_nonneg (radius w - dist (subfieldInvFun N z) (lam.toNNReal • T.β.η)) +
    (1 / 2 : ℝ) * hDistLeLam

end ZeroFreeHalfPlane
