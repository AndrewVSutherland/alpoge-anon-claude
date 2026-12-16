module

public import P.GaloisReductionEstimates.RationalPointHeights.ToExtLen
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
import P.GaloisReductionEstimates.FiltrationReduction.DistBound
import P.Framework.SubmoduleSystems.CAT0Geometry.BoxMatrixIdentityEq
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2
import P.RationalPointApproximation.StepIntegrals.MatrixBound

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinLSeries.LamDenseIsDenseLamData
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0 ResidueGeometry ZeroFreeHalfPlane.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem distLeMatrix_8 (Z : DepSubalgebraEndDegreeDepData B ι R) (y z : M.F) :
    dist (Z.resInProof (y ⊞₂ z)) (Z.resInProof y ⊞₂ Z.resInProof z) ^ 2 ≤
      2 * (conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment - conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment) := by
  have hM : ArithmeticProofFramework.totalRank (M.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans B.matrixIdentity_7
  have hR : ArithmeticProofFramework.totalRank (R.Sub Unit) = 1 := FiniteMassSubmoduleSystem.matrixEqRange.trans Z.hOneIdentity_5
  obtain ⟨m1, n1⟩ := Z.resIdentity_2 y
  obtain ⟨prodEqMul, n2Impl⟩ := Z.resIdentity_2 z
  obtain ⟨-, toNNRealSubmodule⟩ := Z.resIdentity_2 (y ⊞₂ z)
  rw [L2Filtration.matrixIdentity_23 hR, L2Filtration.matrixIdentity_23 hM, m1, prodEqMul]
  have i1Impl := Z.matrixBound_4 (y ⊞₂ z) y
  have i2Impl := Z.matrixBound_4 (y ⊞₂ z) z
  have i3Impl := matrixBound (Z.resInProof (y ⊞₂ z)) (Z.resInProof y) (Z.resInProof z)
  have e1 := ZeroSmulMetricSpaceTheory.matrixIdentity_31 y z
  have e2 := ZeroSmulMetricSpaceTheory.matrixIdentity_31 z y
  rw [boxMidIdentityEq z y] at e2
  have b1Impl := powEqMatrix y z
  have b2Impl := powEqMatrix (Z.resInProof y) (Z.resInProof z)
  rw [n1, n2Impl] at b2Impl
  have d := integrableOnEqIoi (Z.resInProof (y ⊞₂ z)) (Z.resInProof y ⊞₂ Z.resInProof z)
  rw [toNNRealSubmodule] at d
  have c1 := matrixIdentity (y ⊞₂ z) y
  have c2 := matrixIdentity (y ⊞₂ z) z
  have c3Impl := matrixIdentity z y
  nlinarith

theorem matrixBound_115 (Z : DepSubalgebraEndDegreeDepData B ι R) {w y z : M.F} (hw : w.firstMoment = 0) (hy : y.firstMoment = 0) (hz : z.firstMoment = 0) :
    B.surjectiveIffValuation.b w (B.surjectiveIffValuation.isUnitIffEval y) + conePairing w z -
        radius w * √(2 * (conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment - conePairing y z + 2 * radius z)) ≤
      B.surjectiveIffValuation.b w (B.surjectiveIffValuation.isUnitIffEval (y ⊞₂ z)) := by
  have hb := ZeroFreeHalfPlane.matrixBound_12 B.surjectiveIffValuation hw hy hz
  have hu := PairCondition.matrixBound_21 Z z y 1
  rw [_root_.one_smul, NNReal.coe_one, one_mul, ZeroFreeHalfPlane.xIdentity_3 hz] at hu
  have c1 := matrixIdentity (Z.resInProof z).shiftByNegFirstMoment (Z.resInProof y).shiftByNegFirstMoment
  have c2 := matrixIdentity z y
  have hd : 2 * ZeroFreeHalfPlane.polynomialMvPolynomial_2 B.surjectiveIffValuation z y ≤ 2 * (conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment - conePairing y z + 2 * radius z) := by
    unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2
    linarith
  have hs := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hd) (valueNonneg w)
  linarith

theorem relBound_49 (Z : DepSubalgebraEndDegreeDepData B ι R) {y y' : M.F} (hy : y.firstMoment = 0) (hy' : y'.firstMoment = 0) {t₀ : ℝ≥0}
    (ht : 0 < t₀) {w : ℝ} (hw : dist (B.surjectiveIffValuation.isUnitIffEval (t₀ • y)) (B.surjectiveIffValuation.isUnitIffEval (t₀ • y')) ≤ w) :
    dist (Z.resInProof y) (Z.resInProof y') ^ 2 ≤ radius y' ^ 2 - radius y ^ 2 + 2 * radius y * (w + 2) / t₀ := by
  have ht0Impl : (0 : ℝ) < t₀ := ht
  have intermediateFieldAdjoin_54 : (t₀ • y).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hy, mul_zero]
  have hMulIdentityIdentity_4 : (t₀ • y').firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hy', mul_zero]
  have h1 := (B.surjectiveIffValuation.matrixEqDist y (t₀ • y)).1
  rw [ZeroFreeHalfPlane.xIdentity_3 hy, ZeroFreeHalfPlane.xIdentity_3 intermediateFieldAdjoin_54, matrixIdentity_2, matrixEqPow] at h1
  have h2 := ZeroFreeHalfPlane.subLeDist_4 B.surjectiveIffValuation hy (B.surjectiveIffValuation.integralIdentityIdentity (t₀ • y) (t₀ • y)).2.1
    (B.surjectiveIffValuation.integralIdentityIdentity (t₀ • y') (t₀ • y')).2.1
  have h2' := (abs_le.mp h2).2
  have h3 := PairCondition.matrixBound_21 Z y y' t₀
  obtain ⟨m1, n1⟩ := Z.resIdentity_2 y
  obtain ⟨prodEqMul, n2Impl⟩ := Z.resIdentity_2 y'
  rw [ZeroFreeHalfPlane.xIdentity_3 hy, ZeroFreeHalfPlane.xIdentity_3 (m1.trans hy), ZeroFreeHalfPlane.xIdentity_3 (prodEqMul.trans hy')] at h3
  have d := integrableOnEqIoi (Z.resInProof y) (Z.resInProof y')
  rw [n1, n2Impl] at d
  have hw' := mul_le_mul_of_nonneg_left hw (valueNonneg y)
  have key : (t₀ : ℝ) * radius y ^ 2 ≤ t₀ * conePairing (Z.resInProof y) (Z.resInProof y') + radius y * w + 2 * radius y := by linarith
  set X := 2 * radius y * (w + 2) / t₀ with hX
  have e : X * t₀ = 2 * radius y * (w + 2) := by rw [hX]; field_simp
  have k2Impl : 0 ≤ conePairing (Z.resInProof y) (Z.resInProof y') - radius y ^ 2 + X / 2 := by
    by_contra hc
    push_neg at hc
    have := mul_lt_mul_of_pos_left hc ht0Impl
    nlinarith
  linarith

theorem sectorImpl {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {y z : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hz : z.firstMoment = 0)
    (n : v.T.toLatticeSystem.X) (hn : v.integralIdentity n = 0) {t : ℝ≥0} (ht : 0 < t) :
    v.b y n + v.b z n - dist n L2Point.o ^ 2 / (2 * t) -
        (ZeroFreeHalfPlane.polynomialMvPolynomial_2 v ((2 * t) • y) ((2 * t) • z) + ZeroFreeHalfPlane.polynomialMvPolynomial_2 v ((2 * t) • z) ((2 * t) • y)) / (4 * t) -
        radius (y ⊞₂ z) *
          √((ZeroFreeHalfPlane.polynomialMvPolynomial_2 v ((2 * t) • y) ((2 * t) • z) + ZeroFreeHalfPlane.polynomialMvPolynomial_2 v ((2 * t) • z) ((2 * t) • y)) / 2) ≤
      v.b (y ⊞₂ z) n := by
  set s := y ⊞₂ z with hs_defImpl
  set Y := (2 * t) • y with hY
  set SubgroupIntSubmoduleMatrixToHData := (2 * t) • z with hZImpl
  set Δ := ZeroFreeHalfPlane.polynomialMvPolynomial_2 v Y SubgroupIntSubmoduleMatrixToHData + ZeroFreeHalfPlane.polynomialMvPolynomial_2 v SubgroupIntSubmoduleMatrixToHData Y with hΔ
  have ht0Impl : (0 : ℝ) < t := ht
  have hSubgroupZModEqSubmodule : Y.firstMoment = 0 := by rw [hY, L2Filtration.mulIdentity_2, hy, mul_zero]
  have complexInProof_15 : SubgroupIntSubmoduleMatrixToHData.firstMoment = 0 := by rw [hZImpl, L2Filtration.mulIdentity_2, hz, mul_zero]
  have hsmImpl : s.firstMoment = 0 := by rw [hs_defImpl, L2Filtration.addIdentity, hy, hz, add_zero]
  have monicInProof_33 : (t • s).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hsmImpl, mul_zero]
  have hExpBound_9 : ((1 : ℝ) / 2) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hG : geodesicPoint Y SubgroupIntSubmoduleMatrixToHData (1 / 2) = t • s := by
    rw [toNNRealIdentity_2 _ _ hExpBound_9]
    have h1 : (1 - 1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h2 : (1 / 2 : ℝ).toNNReal = 1 / 2 := by ext; norm_num [Real.coe_toNNReal']
    have h3 : (1 / 2 : ℝ≥0) * (2 * t) = t := by rw [← mul_assoc]; norm_num
    rw [h1, h2, hY, hZImpl, smul_smul, smul_smul, h3, hs_defImpl, boxIdentity]
  have matrixInProof_88 := (v.matrixEqDist Y Y).2 n hn
  have hBZ := (v.matrixEqDist SubgroupIntSubmoduleMatrixToHData SubgroupIntSubmoduleMatrixToHData).2 n hn
  rw [ZeroFreeHalfPlane.xIdentity_3 hSubgroupZModEqSubmodule] at matrixInProof_88
  rw [ZeroFreeHalfPlane.xIdentity_3 complexInProof_15] at hBZ
  have toNNRealInProof_4 : v.b Y n = 2 * t * v.b y n := by
    have h := v.natAbsEqMul (2 * t) 0 y n
    rw [L2Filtration.natAbsEqX] at h
    rw [hY, h]
    push_cast
    ring
  have freeChooseBasis : v.b SubgroupIntSubmoduleMatrixToHData n = 2 * t * v.b z n := by
    have h := v.natAbsEqMul (2 * t) 0 z n
    rw [L2Filtration.natAbsEqX] at h
    rw [hZImpl, h]
    push_cast
    ring
  have oneLeMulOfOneLeOfOneLe : radius Y = 2 * t * radius y := by rw [hY, valuationIdentity_3]; push_cast; ring
  have hInlEqBy_3 : radius SubgroupIntSubmoduleMatrixToHData = 2 * t * radius z := by rw [hZImpl, valuationIdentity_3]; push_cast; ring
  rw [toNNRealInProof_4, oneLeMulOfOneLeOfOneLe] at matrixInProof_88
  rw [freeChooseBasis, hInlEqBy_3] at hBZ
  have hDistIdentity_29 : dist Y SubgroupIntSubmoduleMatrixToHData = 2 * t * dist y z := by rw [hY, hZImpl, RadialMetricAction.distIdentity]; push_cast; ring
  have edgeInProof_6 := ZeroFreeHalfPlane.mvPolynomialIffMatrix v hSubgroupZModEqSubmodule complexInProof_15
  rw [hDistIdentity_29] at edgeInProof_6
  have hcnImpl := dist_sq_geodesicPoint_le (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) n hExpBound_9
  have hMulMemDep : dist (v.isUnitIffEval (t • s)) (v.isUnitIffEval Y) ≤ dist (t • s) Y := by
    have h := (v.integralIdentityIdentity (t • s) Y).1
    rwa [ZeroFreeHalfPlane.xIdentity_3 monicInProof_33, ZeroFreeHalfPlane.xIdentity_3 hSubgroupZModEqSubmodule] at h
  have hValueEqZero_21 : dist (v.isUnitIffEval (t • s)) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) ≤ dist (t • s) SubgroupIntSubmoduleMatrixToHData := by
    have h := (v.integralIdentityIdentity (t • s) SubgroupIntSubmoduleMatrixToHData).1
    rwa [ZeroFreeHalfPlane.xIdentity_3 monicInProof_33, ZeroFreeHalfPlane.xIdentity_3 complexInProof_15] at h
  have c1 : dist Y (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y SubgroupIntSubmoduleMatrixToHData ^ 2 := by
    have h := dist_sq_geodesicPoint_le Y SubgroupIntSubmoduleMatrixToHData Y hExpBound_9
    rw [dist_self, hG] at h
    nlinarith [h]
  have c2 : dist SubgroupIntSubmoduleMatrixToHData (t • s) ^ 2 ≤ (1 / 2) ^ 2 * dist Y SubgroupIntSubmoduleMatrixToHData ^ 2 := by
    have h := dist_sq_geodesicPoint_le Y SubgroupIntSubmoduleMatrixToHData SubgroupIntSubmoduleMatrixToHData hExpBound_9
    rw [dist_self, hG, dist_comm SubgroupIntSubmoduleMatrixToHData Y] at h
    nlinarith [h]
  have sq1Impl : dist (v.isUnitIffEval (t • s)) (v.isUnitIffEval Y) ^ 2 ≤ (1 / 2) ^ 2 * dist Y SubgroupIntSubmoduleMatrixToHData ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hMulMemDep 2
    rw [dist_comm (t • s) Y] at h
    linarith
  have sq2Impl : dist (v.isUnitIffEval (t • s)) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) ^ 2 ≤ (1 / 2) ^ 2 * dist Y SubgroupIntSubmoduleMatrixToHData ^ 2 := by
    have h := pow_le_pow_left₀ dist_nonneg hValueEqZero_21 2
    rw [dist_comm (t • s) SubgroupIntSubmoduleMatrixToHData] at h
    linarith
  rw [hDistIdentity_29] at sq1Impl sq2Impl
  have hDistBoundIdentity_3 := dist_sq_geodesicPoint_le (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (v.isUnitIffEval (t • s)) hExpBound_9
  have eD : 0 ≤ Δ := add_nonneg (ZeroFreeHalfPlane.valueNonneg_28 v hSubgroupZModEqSubmodule complexInProof_15) (ZeroFreeHalfPlane.valueNonneg_28 v complexInProof_15 hSubgroupZModEqSubmodule)
  have hA : dist (v.isUnitIffEval (t • s)) (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) ^ 2 ≤ Δ / 2 := by
    rw [hΔ]
    linarith [hDistBoundIdentity_3, edgeInProof_6, sq1Impl, sq2Impl]
  have hd : dist (v.isUnitIffEval (t • s)) (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) ≤ √(Δ / 2) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hA)
  have hbs := (v.matrixEqDist s (t • s)).1
  rw [ZeroFreeHalfPlane.xIdentity_3 hsmImpl, ZeroFreeHalfPlane.xIdentity_3 monicInProof_33, matrixIdentity_2, matrixEqPow] at hbs
  have hFInProof_4 := (v.integralIdentityIdentity (t • s) (t • s)).2.1
  have hlip := (abs_le.mp (ZeroFreeHalfPlane.subLeDist_4 v hsmImpl hn hFInProof_4)).1
  have htriImpl := dist_triangle n (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) (v.isUnitIffEval (t • s))
  have hdc := dist_comm (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) (v.isUnitIffEval (t • s))
  have hs0 := valueNonneg s
  have hAddSubgroupDistinct : dist n (v.isUnitIffEval (t • s)) ≤ dist n (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) + √(Δ / 2) := by linarith
  have hmul := mul_le_mul_of_nonneg_left hAddSubgroupDistinct hs0
  have psImpl : radius s ^ 2 = 2 * radius y ^ 2 + 2 * radius z ^ 2 - dist y z ^ 2 := by
    have h1 := powEqMatrix y z
    have h2 := integrableOnEqIoi y z
    rw [hs_defImpl]
    linarith
  set A := dist n (geodesicPoint (v.isUnitIffEval Y) (v.isUnitIffEval SubgroupIntSubmoduleMatrixToHData) (1 / 2)) with hAEqAdd
  have A2 : A ^ 2 ≤ dist n L2Point.o ^ 2 + t ^ 2 * radius s ^ 2 - 2 * t * (v.b y n + v.b z n) + Δ / 2 := by
    have atTopMemSubMembership_2 : (t : ℝ) ^ 2 * radius s ^ 2 = 2 * t ^ 2 * radius y ^ 2 + 2 * t ^ 2 * radius z ^ 2 - t ^ 2 * dist y z ^ 2 := by
      rw [psImpl]; ring
    rw [hΔ]
    linarith [hcnImpl, matrixInProof_88, hBZ, edgeInProof_6, atTopMemSubMembership_2]
  have am : 2 * t * (radius s * A) ≤ t ^ 2 * radius s ^ 2 + A ^ 2 := by
    linarith [sq_nonneg (t * radius s - A)]
  set injectiveNeSubmatrix := dist n L2Point.o ^ 2 / (2 * (t : ℝ)) with hX1
  set logLeSubmodule := Δ / (4 * (t : ℝ)) with hX2
  have e1 : injectiveNeSubmatrix * (2 * t) = dist n L2Point.o ^ 2 := by rw [hX1]; field_simp
  have e2 : logLeSubmodule * (4 * t) = Δ := by rw [hX2]; field_simp
  have hsA : radius s * A ≤ t * radius s ^ 2 + injectiveNeSubmatrix - (v.b y n + v.b z n) + logLeSubmodule := by
    by_contra hc
    push_neg at hc
    have h := mul_lt_mul_of_pos_left hc ht0Impl
    linarith
  linarith

theorem powBoundInProof_786 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) {u z : L2Filtration 𝔏} (hu : u.firstMoment = 0) (hz : z.firstMoment = 0)
    {r : ℝ≥0} (hr : 0 < r) {e : ℝ} (he : ZeroFreeHalfPlane.polynomialMvPolynomial_2 v u (r • z) ≤ e) :
    ZeroFreeHalfPlane.polynomialMvPolynomial_2 v z u ≤ e * (1 / r + radius z / radius u) + r * radius z ^ 2 / 2 := by
  have hDistLeE : (r • z).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hz, mul_zero]
  have hr0 : (0 : ℝ) < r := hr
  have e0 : 0 ≤ e := (ZeroFreeHalfPlane.valueNonneg_28 v hu hDistLeE).trans he
  have hvu := (v.integralIdentityIdentity u u).2.1
  have hValuationEqOne_3 := (v.integralIdentityIdentity (r • z) (r • z)).2.1
  have hB := (v.matrixEqDist (r • z) (r • z)).2 (v.isUnitIffEval u) hvu
  rw [v.distIdentity_5, ZeroFreeHalfPlane.xIdentity_3 hu, ZeroFreeHalfPlane.xIdentity_3 hDistLeE, valuationIdentity_3] at hB
  have hbs : v.b (r • z) (v.isUnitIffEval u) = r * v.b z (v.isUnitIffEval u) := by
    have h := v.natAbsEqMul r 0 z (v.isUnitIffEval u)
    rwa [L2Filtration.natAbsEqX] at h
  rw [hbs] at hB
  have hL := ZeroFreeHalfPlane.subLeDist_4 v hu hValuationEqOne_3 hvu
  have hL' := (abs_le.mp hL).1
  rw [ZeroFreeHalfPlane.powIdentity_41 v hu] at hL'
  rw [dist_comm (v.isUnitIffEval (r • z)) (v.isUnitIffEval u)] at hL'
  unfold ZeroFreeHalfPlane.polynomialMvPolynomial_2 at he ⊢
  rw [matrixIdentity_2] at he
  rw [matrixIdentity z u]
  have key : 2 * r * (v.b z (v.isUnitIffEval u) - conePairing u z) ≤ 2 * e + r ^ 2 * radius z ^ 2 := by
    linarith [sq_nonneg (radius u - dist (v.isUnitIffEval u) (v.isUnitIffEval (r • z)))]
  have t1 : v.b z (v.isUnitIffEval u) - conePairing u z ≤ e / r + r * radius z ^ 2 / 2 := by
    have q : e / r * r = e := by field_simp
    nlinarith
  have t2 : 0 ≤ e * (radius z / radius u) := mul_nonneg e0 (div_nonneg (valueNonneg z) (valueNonneg u))
  have t3Impl : e * (1 / r + radius z / radius u) = e / r + e * (radius z / radius u) := by ring
  linarith

theorem matrixEqCone {K : Type} [Field K] {N : FiniteMassSubmoduleSystem.{0} K} {ξ α k ζ : N.F} {t' : ℝ≥0} (ht' : 0 < t') {δ : ℝ}
    (hd : dist ξ α ≤ radius k) (hk : radius k ^ 2 - δ ≤ conePairing ξ k) (hα : conePairing α (ζ ⊞₂ t' • k) ≤ t' * δ) :
    conePairing ξ ζ ≤ conePairing k ζ + radius ζ ^ 2 / (2 * t') + 2 * t' * δ := by
  have ht : (0 : ℝ) < t' := ht'
  have h1 : conePairing ξ ζ + t' * conePairing ξ k ≤ conePairing ξ (ζ ⊞₂ t' • k) := by
    have h := matrixBound ξ ζ (t' • k)
    rwa [matrixIdentity_2] at h
  have h2 : conePairing ξ (ζ ⊞₂ t' • k) - conePairing α (ζ ⊞₂ t' • k) ≤ radius (ζ ⊞₂ t' • k) * dist ξ α := by
    have h := matrixLeDist (ζ ⊞₂ t' • k) ξ α
    rwa [matrixIdentity (ζ ⊞₂ t' • k) ξ, matrixIdentity (ζ ⊞₂ t' • k) α] at h
  have h3 : radius (ζ ⊞₂ t' • k) ^ 2 = radius ζ ^ 2 + (t' : ℝ) ^ 2 * radius k ^ 2 + 2 * t' * conePairing k ζ := by
    rw [powEqMatrix, valuationIdentity_3, matrixIdentity_2, matrixIdentity ζ k]
    ring
  have h4 : radius (ζ ⊞₂ t' • k) * dist ξ α ≤ radius (ζ ⊞₂ t' • k) * radius k :=
    mul_le_mul_of_nonneg_left hd (valueNonneg _)
  have h5 : 2 * t' * (radius (ζ ⊞₂ t' • k) * radius k) ≤ radius (ζ ⊞₂ t' • k) ^ 2 + (t' : ℝ) ^ 2 * radius k ^ 2 := by
    nlinarith [sq_nonneg (radius (ζ ⊞₂ t' • k) - t' * radius k)]
  have h6Impl : (t' : ℝ) * (radius k ^ 2 - δ) ≤ t' * conePairing ξ k := mul_le_mul_of_nonneg_left hk ht.le
  have hA : conePairing ξ ζ ≤ 2 * t' * δ + radius (ζ ⊞₂ t' • k) * radius k - t' * radius k ^ 2 := by linarith
  have hB := mul_le_mul_of_nonneg_left hA (by positivity : (0 : ℝ) ≤ 2 * t')
  have hC : 2 * t' * conePairing ξ ζ ≤ 2 * t' * (conePairing k ζ + 2 * t' * δ) + radius ζ ^ 2 := by nlinarith
  have e : radius ζ ^ 2 / (2 * (t' : ℝ)) * (2 * t') = radius ζ ^ 2 := by field_simp
  nlinarith

end ArtinLSeries.LamDenseIsDenseLamData
