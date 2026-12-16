module
public import P.LogMeasureWeights.WeightFamilyBounds.SubmoduleZModLamLamData
public import P.PrimeDigitModels.FibDistanceBounds.DistLeSubmodule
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

theorem sqrtLePow_3 {t lam e CoeffConstantZeroCondition : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0} (h : LamValuePosKPosLamData t lam e CoeffConstantZeroCondition k i₀ n om)
    {submoduleZMod_135 submoduleZMod_136 : MixedSampleSpace → ZMod (p ^ n)} (toNNRealInProof_27 : IsUniformLocal (pairVariables submoduleZMod_135 submoduleZMod_136)) {N' : Finset (OnePoint (ZMod p))} {ε₁ δ : ℝ}
    (T : SubmoduleZModLamLamData IsSymmSubCondition n submoduleZMod_135 submoduleZMod_136 t lam e k om N' ε₁ δ) {N : Finset (OnePoint (ZMod p))} (hN : N.card = k)
    (hNN : Disjoint N N') (L L' : OnePoint (ZMod p) → MixedSampleSpace → ZMod (p ^ n))
    (hF : ∀ v ∈ N, MatrixCondition_2 submoduleZMod_135 submoduleZMod_136 v (L v) (L' v)) (y : OnePoint (ZMod p) → W.M.F) (hy : ∀ v ∈ N, SubmoduleMatrixSubmoduleSize (y v))
    (B : OnePoint (ZMod p) → FamElimInrDepNilData) (z : OnePoint (ZMod p) → W.M.F) {η : ℝ} (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (hz : ∀ v ∈ N, dist (z v) (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) (L v) ⊞₂ spanRange IsSymmSubCondition n om (L' v)) ⊞₂ y v) ⊞₂
      (SpaceIsCompactCondition.polynomialMvPolynomial e).toNNReal • (B v).existsCharZeroIsAlgClosed W)) ≤ t * η)
    {M : ℝ} (hM : 1 ≤ M) (hMb : cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om) ≤ M)
    (hε₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ 1) (hδ₀ : 0 ≤ δ) (hδ : δ ≤ ε₁) :
    dist ((subfieldInvFun N z).ringHomBound (onePointEmbedding (K := PrimeFieldClosure p) p ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • labSpanRange IsSymmSubCondition n (toNNRealLam t lam e om) (toNNRealInProof_7 e om) submoduleZMod_135 submoduleZMod_136 ((0 : ZMod p) : OnePoint (ZMod p))) ^ 2 ≤
      2 * (radius (subfieldInvFun N z) ^ 2 - lam ^ 2 * (cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) +
        cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om))) + 40 * lam ^ 2 * M * (η + ε₁) := by
  classical
  set R := onePointEmbedding (K := PrimeFieldClosure p) p with hR
  set G := cardEqT p n (toNNRealLam t lam e om) (toNNRealLam t lam e om) + cardEqT p n (toNNRealInProof_7 e om) (toNNRealInProof_7 e om) with hG
  set submoduleInProof_8 := eNNRealLeMetric p n (toNNRealLam t lam e om) + eNNRealLeMetric p n (toNNRealInProof_7 e om) with hmb
  set polynomialMvPolynomial := SpaceIsCompactCondition.polynomialMvPolynomial e with intermediateFieldAdjoin_53
  have ht : 0 < t := h.valuePos_5
  have hk : (1 : ℝ) ≤ k := by exact_mod_cast h.k_pos
  have hlam : 0 < lam := by rw [h.univIdentity]; positivity
  have hValueNonneg_62 : 0 ≤ polynomialMvPolynomial := by rw [intermediateFieldAdjoin_53, SpaceIsCompactCondition.polynomialMvPolynomial]; linarith [h.valuePos]
  have hEvalIdentity_11 : polynomialMvPolynomial ≤ 1 := by rw [intermediateFieldAdjoin_53, SpaceIsCompactCondition.polynomialMvPolynomial]; linarith [h.addLeLog]
  have hT : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ ht.le
  have hL : ((lam.toNNReal : ℝ≥0) : ℝ) = lam := Real.coe_toNNReal _ hlam.le
  have intermediateFieldInProof_131 : ((polynomialMvPolynomial.toNNReal : ℝ≥0) : ℝ) = polynomialMvPolynomial := Real.coe_toNNReal _ hValueNonneg_62
  obtain ⟨hSumMemSupport, hsY⟩ := measurableConditionToNNReal h
  set x0 := labSpanRange IsSymmSubCondition n (toNNRealLam t lam e om) (toNNRealInProof_7 e om) submoduleZMod_135 submoduleZMod_136 ((0 : ZMod p) : OnePoint (ZMod p)) with hx0
  have hnb : radius x0 ^ 2 = G := Cone.MvPolynomialPolynomialConstBallData.powEqAdd IsSymmSubCondition hSumMemSupport hsY toNNRealInProof_27 _
  have hG0Impl : 0 ≤ G := hnb ▸ sq_nonneg _
  set s := √G with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsG : s ^ 2 = G := Real.sq_sqrt hG0Impl
  have hnx : radius x0 = s := by
    rw [hs, ← hnb, Real.sqrt_sq (RadialMetricAction.valueNonneg _)]
  have hOneLeSM : s ≤ M := by
    have h1 : s ≤ √M := Real.sqrt_le_sqrt hMb
    have h2 : √M ≤ M := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  have hinv : ∀ u, Function.invFun R (R u) = u := fun u => Function.leftInverse_invFun R.injective u
  have hcard : (N.map R).card = k := by rw [Finset.card_map, hN]
  have elimNode : ∀ u ∈ N, ∀ v : OnePoint (PrimeFieldClosure p),
      submonoidEnd.isIntegralToSubring v (t.toNNReal • (spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u))) T.b.η -
          t * polynomialMvPolynomial * (submoduleInProof_8 + δ) ≤
        submonoidEnd.isIntegralToSubring v (t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u)) ⊞₂ y u) ⊞₂
          polynomialMvPolynomial.toNNReal • (B u).existsCharZeroIsAlgClosed W)) T.b.η := by
    intro u hu v
    have hpos := T.b.pos (y u) (hy u hu)
    have hneg := T.b.neg (B u)
    rw [RadialMetricAction.boxIdentity t.toNNReal ((spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u)) ⊞₂ y u),
      RadialMetricAction.boxIdentity t.toNNReal (spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u)) (y u)]
    have e1 := submonoidEnd.addBound_8 T.b.η v
      (t.toNNReal • (spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u)) ⊞₂ t.toNNReal • y u)
      (t.toNNReal • polynomialMvPolynomial.toNNReal • (B u).existsCharZeroIsAlgClosed W)
    have e2 := submonoidEnd.addBound_8 T.b.η v
      (t.toNNReal • (spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂ spanRange IsSymmSubCondition n om (L' u))) (t.toNNReal • y u)
    rw [submonoidEnd.matrixLintegralCongrEq, RadialMetricAction.matrixIdentity_4, hT] at e2
    rw [submonoidEnd.matrixLintegralCongrEq, submonoidEnd.matrixLintegralCongrEq, RadialMetricAction.matrixIdentity_4, RadialMetricAction.matrixIdentity_4, hT, intermediateFieldInProof_131] at e1
    have h1 : 0 ≤ t * conePairing (submonoidEnd.coeffEqSupport _ (y u)) T.b.η := mul_nonneg ht.le hpos
    have h2 : t * polynomialMvPolynomial * (-eNNRealLeMetric p n (toNNRealLam t lam e om) - eNNRealLeMetric p n (toNNRealInProof_7 e om) - δ) ≤
        t * polynomialMvPolynomial * conePairing (submonoidEnd.coeffEqSupport _ ((B u).existsCharZeroIsAlgClosed W)) T.b.η :=
      mul_le_mul_of_nonneg_left hneg (mul_nonneg ht.le hValueNonneg_62)
    rw [hmb]
    linarith
  set lab : OnePoint (ZMod p) → W.M.F := fun u => t.toNNReal • (((spanRange IsSymmSubCondition n (towerConstants om n) (L u) ⊞₂
    spanRange IsSymmSubCondition n om (L' u)) ⊞₂ y u) ⊞₂ polynomialMvPolynomial.toNNReal • (B u).existsCharZeroIsAlgClosed W) with hlab
  have elimPos := T.hCardIdentity_2 N hNN hN L L' hF
  have hsum : ∑ v ∈ N.map R, submonoidEnd.isIntegralToSubring v (t.toNNReal • (spanRange IsSymmSubCondition n (towerConstants om n) (L (Function.invFun R v)) ⊞₂
        spanRange IsSymmSubCondition n om (L' (Function.invFun R v)))) T.b.η - ∑ _v ∈ N.map R, t * polynomialMvPolynomial * (submoduleInProof_8 + δ) ≤
      ∑ v ∈ N.map R, submonoidEnd.isIntegralToSubring v (lab (Function.invFun R v)) T.b.η := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun v hvImpl => ?_
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [hinv]
    exact elimNode u hu _
  rw [Finset.sum_const, hcard, nsmul_eq_mul] at hsum
  have zeroLeCardDistinct : (k : ℝ) * (t * polynomialMvPolynomial * (submoduleInProof_8 + δ)) = lam * polynomialMvPolynomial * (submoduleInProof_8 + δ) := by rw [h.univIdentity]; ring
  have hdegImpl : lam * (G - ε₁ - polynomialMvPolynomial * δ) ≤ submonoidEnd.TotalDegreeTopCondition (N.map R) (fun v => lab (Function.invFun R v)) T.b.η := by
    unfold submonoidEnd.TotalDegreeTopCondition at elimPos ⊢
    rw [← intermediateFieldAdjoin_53, ← hmb] at elimPos
    linarith
  set ξ := lam.toNNReal • T.b.η with intermediateFieldMemAdjoinSimple_2
  have hξ : ξ.MatrixSubmonoidEndCondition := T.b.transNeENNReal.smul _
  have hfb : dist (T.b.η.ringHomBound (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 ≤ ε₁ := T.b.hDistBound_2 _
  have hCardEqBy_17 : radius T.b.η ≤ s + ε₁ := by
    rw [← submonoidEnd.matrixIdentityMatrixEq T.b.η (R ((0 : ZMod p) : OnePoint (ZMod p))), ← hnx]
    simp only [RadialMetricAction.radius]
    linarith [dist_triangle (T.b.η.ringHomBound (R ((0 : ZMod p) : OnePoint (ZMod p)))) x0 0]
  have hLtOfLtOfLeIdentity_8 : radius ξ ≤ lam * (s + ε₁) := by
    rw [intermediateFieldMemAdjoinSimple_2, RadialMetricAction.valuationIdentity_3, hL]
    exact mul_le_mul_of_nonneg_left hCardEqBy_17 hlam.le
  have hx : dist (ξ.ringHomBound (R ((0 : ZMod p) : OnePoint (ZMod p)))) (lam.toNNReal • x0) ≤ lam * ε₁ := by
    rw [intermediateFieldMemAdjoinSimple_2, submonoidEnd.matrixMatrixIdentityEq, RadialMetricAction.distIdentity, hL]
    exact mul_le_mul_of_nonneg_left hfb hlam.le
  have hD : lam ^ 2 * (G - ε₁ - polynomialMvPolynomial * δ) ≤ submonoidEnd.TotalDegreeTopCondition (N.map R) (fun v => lab (Function.invFun R v)) ξ := by
    rw [intermediateFieldMemAdjoinSimple_2, submonoidEnd.mulIdentity_38, hL]
    have := mul_le_mul_of_nonneg_left hdegImpl hlam.le
    calc lam ^ 2 * (G - ε₁ - polynomialMvPolynomial * δ) = lam * (lam * (G - ε₁ - polynomialMvPolynomial * δ)) := by ring
      _ ≤ _ := this
  have hn : radius ξ ^ 2 ≤ lam ^ 2 * (G - ε₁ - polynomialMvPolynomial * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + polynomialMvPolynomial * δ) := by
    have h1 : radius ξ ^ 2 ≤ (lam * (s + ε₁)) ^ 2 := pow_le_pow_left₀ (RadialMetricAction.valueNonneg _) hLtOfLtOfLeIdentity_8 2
    have h2 : (lam * (s + ε₁)) ^ 2 = lam ^ 2 * (G - ε₁ - polynomialMvPolynomial * δ) + lam ^ 2 * (2 * ε₁ * s + ε₁ ^ 2 + ε₁ + polynomialMvPolynomial * δ) := by
      rw [← hsG]; ring
    linarith
  have hzzImpl : ∀ v ∈ N.map R, dist (z (Function.invFun R v)) (lab (Function.invFun R v)) ≤ t * η := by
    intro v hvImpl
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 hvImpl
    rw [hinv]
    exact hz u hu
  have key := distLeSubmodule p (N.map R) (fun v => z (Function.invFun R v)) (fun v => lab (Function.invFun R v)) hξ
    (R ((0 : ZMod p) : OnePoint (ZMod p))) (lam.toNNReal • x0) hD hn hzzImpl hx
  rw [Cone.subfieldInvFun, ← hR, submoduleIdentity_2]
  rw [hcard] at key
  have h4 : (k : ℝ) * (t * η) * radius ξ ≤ lam * η * (lam * (s + ε₁)) := by
    rw [show (k : ℝ) * (t * η) = lam * η by rw [h.univIdentity]; ring]
    exact mul_le_mul_of_nonneg_left hLtOfLtOfLeIdentity_8 (mul_nonneg hlam.le hη)
  have hb1 : polynomialMvPolynomial * δ ≤ ε₁ := by
    have := mul_le_mul_of_nonneg_right hEvalIdentity_11 hδ₀
    linarith
  have hb2 : ε₁ * s ≤ ε₁ * M := mul_le_mul_of_nonneg_left hOneLeSM hε₀
  have coeffInProof_53 : ε₁ ^ 2 ≤ ε₁ := by rw [_root_.sq]; exact mul_le_of_le_one_left hε₀ hε₁
  have realInProof_35 : η * s ≤ η * M := mul_le_mul_of_nonneg_left hOneLeSM hη
  have hBernoulliEqBernoulli'EqZeroOfOdd : η * ε₁ ≤ η := mul_le_of_le_one_right hη hε₁
  have hVAddEqB : ε₁ ≤ M * ε₁ := le_mul_of_one_le_left hε₀ hM
  have hPowEqPowLeOfLeOne_2 : η ≤ M * η := le_mul_of_one_le_left hη hM
  have hbrImpl : 4 * ε₁ + 4 * (polynomialMvPolynomial * δ) + 4 * (ε₁ * s) + 4 * ε₁ ^ 2 + 4 * (η * s) + 4 * (η * ε₁) ≤
      40 * M * (η + ε₁) := by linarith
  have hfin := mul_le_mul_of_nonneg_left hbrImpl (sq_nonneg lam)
  linarith

end ZeroFreeHalfPlane
