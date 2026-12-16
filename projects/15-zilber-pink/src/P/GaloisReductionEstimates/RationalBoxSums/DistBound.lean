module

public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
open Filter Topology
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem distLePow_30 {x u : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu0 : u ≠ 0)
    (h : polynomialMvPolynomial_2 v u x = 0) {T : ℝ≥0} (hT0Impl : 0 < T) (hT : radius x ≤ T * radius u) :
    dist x (T • u) ^ 2 - dist (v.isUnitIffEval x) (v.isUnitIffEval (T • u)) ^ 2 ≤ radius x ^ 2 := by
  have hTuImpl : (T • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have hn : 0 < radius u := lt_of_le_of_ne (valueNonneg u) (fun h0 => hu0 (iffDistEqZeroDistIdentity.mp h0.symm))
  have hLtOfLtOfLeIdentity : (0 : ℝ) < T := hT0Impl
  have hbT : v.b u (v.isUnitIffEval (T • u)) = T * radius u ^ 2 := by
    have h1 := v.natAbsEqMul T 0 u (v.isUnitIffEval (T • u))
    rw [L2Filtration.natAbsEqX, powIdentity_41 v hTuImpl, valuationIdentity_3] at h1
    have h2 : (T : ℝ) * v.b u (v.isUnitIffEval (T • u)) = (T : ℝ) * (T * radius u ^ 2) := by rw [← h1]; ring
    exact mul_left_cancel₀ hLtOfLtOfLeIdentity.ne' h2
  have hbx : v.b u (v.isUnitIffEval x) = conePairing u x := by unfold polynomialMvPolynomial_2 at h; linarith
  have hl := subLeDist_4 v hu (v.integralIdentityIdentity x x).2.1 (v.integralIdentityIdentity (T • u) (T • u)).2.1
  rw [hbx, hbT] at hl
  have hA := (abs_le.mp hl).1
  have hcs : conePairing u x ≤ radius u * radius x := le_trans (le_abs_self _) (matrixLeMul u x)
  have hB : 0 ≤ (T : ℝ) * radius u ^ 2 - conePairing u x := by nlinarith [valueNonneg x]
  have hD : dist x (T • u) ^ 2 = radius x ^ 2 + (T : ℝ) ^ 2 * radius u ^ 2 - 2 * T * conePairing u x := by
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2, matrixIdentity x u]; ring
  have hAB : (T : ℝ) * radius u ^ 2 - conePairing u x ≤ radius u * dist (v.isUnitIffEval x) (v.isUnitIffEval (T • u)) := by linarith
  have hsq := mul_self_le_mul_self hB hAB
  have key : radius u ^ 2 * ((T : ℝ) ^ 2 * radius u ^ 2 - 2 * T * conePairing u x) ≤
      radius u ^ 2 * dist (v.isUnitIffEval x) (v.isUnitIffEval (T • u)) ^ 2 := by
    nlinarith [sq_nonneg (conePairing u x)]
  have key2Impl := le_of_mul_le_mul_left key (by positivity)
  rw [hD]
  linarith

theorem distLePow_48 {x u : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu0 : u ≠ 0)
    (h : polynomialMvPolynomial_2 v u x = 0) {T : ℝ} (coefficientNormInProof : 1 ≤ T) (hT : radius x ≤ T * radius u) :
    dist (v.isUnitIffEval (geodesicPoint x (T.toNNReal • u) T⁻¹)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) ^ 2 ≤
      T⁻¹ * radius x ^ 2 := by
  have hT0Impl : (0 : ℝ) < T := by linarith
  have hTn : ((T.toNNReal : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT0Impl.le
  have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hT0Impl.le, inv_le_one_of_one_le₀ coefficientNormInProof⟩
  have hTuImpl : (T.toNNReal • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have hg : (geodesicPoint x (T.toNNReal • u) T⁻¹).firstMoment = 0 := by
    rw [toNNRealIdentity_2 _ _ hs, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, L2Filtration.mulIdentity_2, hx, hTuImpl]; ring
  have hcnImpl := dist_sq_geodesicPoint_le (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) (v.isUnitIffEval (geodesicPoint x (T.toNNReal • u) T⁻¹)) hs
  have h1 : dist (v.isUnitIffEval (geodesicPoint x (T.toNNReal • u) T⁻¹)) (v.isUnitIffEval x) ≤ T⁻¹ * dist x (T.toNNReal • u) := by
    have := (v.integralIdentityIdentity (geodesicPoint x (T.toNNReal • u) T⁻¹) x).1
    rw [xIdentity_3 hg, xIdentity_3 hx, dist_comm (geodesicPoint x (T.toNNReal • u) T⁻¹) x,
      distIdentity_13 _ _ hs] at this
    exact this
  have h2 : dist (v.isUnitIffEval (geodesicPoint x (T.toNNReal • u) T⁻¹)) (v.isUnitIffEval (T.toNNReal • u)) ≤
      (1 - T⁻¹) * dist x (T.toNNReal • u) := by
    have := (v.integralIdentityIdentity (geodesicPoint x (T.toNNReal • u) T⁻¹) (T.toNNReal • u)).1
    rw [xIdentity_3 hg, xIdentity_3 hTuImpl, distIdentity_16 _ _ hs] at this
    exact this
  have hMatrixBound := distLePow_30 v hx hu hu0 h (T := T.toNNReal) (Real.toNNReal_pos.mpr hT0Impl)
    (by rw [hTn]; exact hT)
  have ha2Impl := mul_self_le_mul_self dist_nonneg h1
  have hc2Impl := mul_self_le_mul_self dist_nonneg h2
  have hs1 : 0 ≤ 1 - T⁻¹ := sub_nonneg.mpr hs.2
  have hss : 0 ≤ T⁻¹ * (1 - T⁻¹) := mul_nonneg hs.1 hs1
  have hMatrixBound_10 := mul_le_mul_of_nonneg_left hMatrixBound hss
  have hA := mul_le_mul_of_nonneg_left ha2Impl hs1
  have hC := mul_le_mul_of_nonneg_left hc2Impl hs.1
  have hx2 : 0 ≤ T⁻¹ * T⁻¹ * radius x ^ 2 := by positivity
  nlinarith

theorem distBound_90 {p p' u : L2Filtration 𝔏} (hp : p.firstMoment = 0) (hp' : p'.firstMoment = 0) (hu : u.firstMoment = 0)
    (h : polynomialMvPolynomial_2 v u p = 0) (h' : polynomialMvPolynomial_2 v u p' = 0) :
    dist (v.isUnitIffEval (p ⊞₂ u)) (v.isUnitIffEval (p' ⊞₂ u)) ≤ dist (v.isUnitIffEval p) (v.isUnitIffEval p') := by
  by_cases hu0 : u = 0
  · subst hu0
    rw [boxEqTop, boxEqTop]
  have hn : 0 < radius u := lt_of_le_of_ne (valueNonneg u) (fun h0 => hu0 (iffDistEqZeroDistIdentity.mp h0.symm))
  have hbound : ∀ {x : L2Filtration 𝔏}, x.firstMoment = 0 → polynomialMvPolynomial_2 v u x = 0 → ∀ T : ℝ, 1 ≤ T → radius x ≤ T * radius u →
      dist (v.isUnitIffEval (x ⊞₂ u)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) ≤ (T⁻¹ + √(T⁻¹)) * radius x := by
    intro x hx hd T coefficientNormInProof hT
    have hT0Impl : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hT0Impl.le, inv_le_one_of_one_le₀ coefficientNormInProof⟩
    have hprodImpl : T⁻¹.toNNReal * T.toNNReal = 1 := by
      apply NNReal.eq
      rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.1, Real.coe_toNNReal _ hT0Impl.le, NNReal.coe_one]
      exact inv_mul_cancel₀ hT0Impl.ne'
    have hExpIdentity_4 : geodesicPoint x (T.toNNReal • u) T⁻¹ = (1 - T⁻¹).toNNReal • x ⊞₂ u := by
      rw [toNNRealIdentity_2 _ _ hs, smul_smul, hprodImpl, one_smul]
    have valuationAlgebraMap_5 := distLePow_48 v hx hu hu0 hd coefficientNormInProof hT
    rw [hExpIdentity_4] at valuationAlgebraMap_5
    have hc : ((1 - T⁻¹).toNNReal • x ⊞₂ u).firstMoment = 0 := by
      rw [L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hx, hu]; ring
    have prodMulDistribHprod : (x ⊞₂ u).firstMoment = 0 := by rw [L2Filtration.addIdentity, hx, hu]; ring
    have h1 : dist (v.isUnitIffEval (x ⊞₂ u)) (v.isUnitIffEval ((1 - T⁻¹).toNNReal • x ⊞₂ u)) ≤ T⁻¹ * radius x := by
      have := (v.integralIdentityIdentity (x ⊞₂ u) ((1 - T⁻¹).toNNReal • x ⊞₂ u)).1
      rw [xIdentity_3 prodMulDistribHprod, xIdentity_3 hc] at this
      refine this.trans ((distBound _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      have hr := RadialMetricAction.dist_smul_smul_eq_abs_sub (1 : ℝ≥0) (1 - T⁻¹).toNNReal x
      rw [one_smul, NNReal.coe_one, Real.coe_toNNReal _ (sub_nonneg.mpr hs.2),
        show (1 : ℝ) - (1 - T⁻¹) = T⁻¹ by ring, abs_of_nonneg hs.1] at hr
      rw [hr]
      exact le_rfl
    have h2 : dist (v.isUnitIffEval ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) ≤
        √(T⁻¹) * radius x := by
      have := Real.sqrt_le_sqrt valuationAlgebraMap_5
      rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_mul hs.1, Real.sqrt_sq (valueNonneg x)] at this
    calc dist (v.isUnitIffEval (x ⊞₂ u)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹)
        ≤ dist (v.isUnitIffEval (x ⊞₂ u)) (v.isUnitIffEval ((1 - T⁻¹).toNNReal • x ⊞₂ u)) +
          dist (v.isUnitIffEval ((1 - T⁻¹).toNNReal • x ⊞₂ u)) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) :=
          dist_triangle _ _ _
      _ ≤ T⁻¹ * radius x + √(T⁻¹) * radius x := add_le_add h1 h2
      _ = (T⁻¹ + √(T⁻¹)) * radius x := by ring
  have hmainImpl : ∀ T : ℝ, max 1 (max (radius p / radius u) (radius p' / radius u)) ≤ T →
      dist (v.isUnitIffEval (p ⊞₂ u)) (v.isUnitIffEval (p' ⊞₂ u)) ≤
        dist (v.isUnitIffEval p) (v.isUnitIffEval p') + (T⁻¹ + √(T⁻¹)) * (radius p + radius p') := by
    intro T hT
    have coefficientNormInProof : 1 ≤ T := le_trans (le_max_left _ _) hT
    have hT0Impl : (0 : ℝ) < T := by linarith
    have hs : T⁻¹ ∈ Set.Icc (0 : ℝ) 1 := ⟨inv_nonneg.mpr hT0Impl.le, inv_le_one_of_one_le₀ coefficientNormInProof⟩
    have hPowEqPolynomial : radius p ≤ T * radius u := by
      have : radius p / radius u ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have hPowIdentity_158 : radius p' ≤ T * radius u := by
      have : radius p' / radius u ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
      rwa [div_le_iff₀ hn] at this
    have b1Impl := hbound hp h T coefficientNormInProof hPowEqPolynomial
    have b2Impl := hbound hp' h' T coefficientNormInProof hPowIdentity_158
    have b3Impl := dist_geodesicPoint_le (v.isUnitIffEval p) (v.isUnitIffEval (T.toNNReal • u)) (v.isUnitIffEval p') (v.isUnitIffEval (T.toNNReal • u)) hs
    rw [dist_self, mul_zero, add_zero] at b3Impl
    have hd0Impl := dist_nonneg (x := v.isUnitIffEval p) (y := v.isUnitIffEval p')
    have hsdImpl := mul_nonneg hs.1 hd0Impl
    calc dist (v.isUnitIffEval (p ⊞₂ u)) (v.isUnitIffEval (p' ⊞₂ u))
        ≤ dist (v.isUnitIffEval (p ⊞₂ u)) (geodesicPoint (v.isUnitIffEval p) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) +
          dist (geodesicPoint (v.isUnitIffEval p) (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) (geodesicPoint (v.isUnitIffEval p') (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) +
          dist (geodesicPoint (v.isUnitIffEval p') (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) (v.isUnitIffEval (p' ⊞₂ u)) := dist_triangle4 _ _ _ _
      _ ≤ (T⁻¹ + √(T⁻¹)) * radius p + (1 - T⁻¹) * dist (v.isUnitIffEval p) (v.isUnitIffEval p') +
          (T⁻¹ + √(T⁻¹)) * radius p' := by
          rw [dist_comm (geodesicPoint (v.isUnitIffEval p') (v.isUnitIffEval (T.toNNReal • u)) T⁻¹) (v.isUnitIffEval (p' ⊞₂ u))]
          exact add_le_add (add_le_add b1Impl b3Impl) b2Impl
      _ ≤ dist (v.isUnitIffEval p) (v.isUnitIffEval p') + (T⁻¹ + √(T⁻¹)) * (radius p + radius p') := by nlinarith
  have hlim : Tendsto (fun T : ℝ => dist (v.isUnitIffEval p) (v.isUnitIffEval p') + (T⁻¹ + √(T⁻¹)) * (radius p + radius p')) atTop
      (𝓝 (dist (v.isUnitIffEval p) (v.isUnitIffEval p'))) := by
    have h1 : Tendsto (fun T : ℝ => T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have h2 : Tendsto (fun T : ℝ => √(T⁻¹)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp h1
      simpa [Function.comp_def, Real.sqrt_zero] using this
    have := ((h1.add h2).mul_const (radius p + radius p')).const_add (dist (v.isUnitIffEval p) (v.isUnitIffEval p'))
    simpa using this
  exact ge_of_tendsto hlim (eventually_atTop.2 ⟨_, hmainImpl⟩)

end ZeroFreeHalfPlane
