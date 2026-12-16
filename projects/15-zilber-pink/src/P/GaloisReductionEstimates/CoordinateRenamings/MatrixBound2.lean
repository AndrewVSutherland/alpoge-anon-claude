module

public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem matrixBound_191 {y x u : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) {s : ℝ}
    (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - s) * v.b y (v.isUnitIffEval x) + conePairing y u - radius y * √(radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x) - radius y * (s * radius x) ≤
      v.b y (v.isUnitIffEval (x ⊞₂ u)) := by
  have hs : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs0.le, hs1⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ≥0, σ = s.toNNReal := ⟨_, rfl⟩
  have sizedInProof_31 : (σ : ℝ) = s := by rw [hσ]; exact Real.coe_toNNReal s hs0.le
  have algebraMapInProof_146 : σ ≠ 0 := by
    intro h
    rw [h, NNReal.coe_zero] at sizedInProof_31
    linarith
  obtain ⟨t, ht⟩ : ∃ t : ℝ≥0, t = σ⁻¹ := ⟨_, rfl⟩
  have htsImpl : (t : ℝ) * s = 1 := by
    rw [ht, NNReal.coe_inv, sizedInProof_31]
    exact inv_mul_cancel₀ hs0.ne'
  have ht0Impl : (0 : ℝ) ≤ t := t.2
  have hmuImpl : (t • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have hvx : v.integralIdentity (v.isUnitIffEval x) = 0 := (v.integralIdentityIdentity x x).2.1
  have hvt : v.integralIdentity (v.isUnitIffEval (t • u)) = 0 := (v.integralIdentityIdentity (t • u) (t • u)).2.1
  have hbt : v.b u (v.isUnitIffEval (t • u)) = t * radius u ^ 2 := by
    have h1 := powIdentity_41 v hmuImpl
    have h2 := v.natAbsEqMul t 0 u (v.isUnitIffEval (t • u))
    rw [L2Filtration.natAbsEqX] at h2
    rw [h2, valuationIdentity_3] at h1
    have h3 : (t : ℝ) * (v.b u (v.isUnitIffEval (t • u)) - t * radius u ^ 2) = 0 := by rw [mul_sub, h1]; ring
    rcases mul_eq_zero.mp h3 with h | h
    · rw [h, zero_mul] at htsImpl; exact absurd htsImpl zero_ne_one
    · linarith
  have he0 : 0 ≤ polynomialMvPolynomial_2 v u x := valueNonneg_28 v hu hx
  have hD2Impl : dist x (t • u) ^ 2 = radius x ^ 2 + (t : ℝ) ^ 2 * radius u ^ 2 - 2 * t * conePairing x u := by
    rw [integrableOnEqIoi, valuationIdentity_3, matrixIdentity_2]; ring
  have equationInProof : (t : ℝ) * radius u ^ 2 - (conePairing u x + polynomialMvPolynomial_2 v u x) ≤
      radius u * dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) := by
    have h1 : v.b u (v.isUnitIffEval x) = conePairing u x + polynomialMvPolynomial_2 v u x := by rw [polynomialMvPolynomial_2]; ring
    have h2 := (abs_le.mp (subLeDist_4 v hu hvx hvt)).1
    rw [← h1, ← hbt]
    linarith
  have hMatrixBound : dist x (t • u) ^ 2 - dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) ^ 2 ≤ radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x := by
    have hsq : 0 ≤ (dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) - t * radius u) ^ 2 := sq_nonneg _
    have hm : (t : ℝ) * ((t : ℝ) * radius u ^ 2 - (conePairing u x + polynomialMvPolynomial_2 v u x)) ≤
        t * (radius u * dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u))) := mul_le_mul_of_nonneg_left equationInProof ht0Impl
    rw [hD2Impl, matrixIdentity x u]
    nlinarith [hsq, hm]
  have hDenIdentity_3 := v.distSubZero y (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s hs
  have hfarImpl : (t : ℝ) * conePairing y u ≤ v.b y (v.isUnitIffEval (t • u)) := by
    have h := (v.matrixEqDist y (t • u)).1
    rw [xIdentity_3 hy, xIdentity_3 hmuImpl, matrixIdentity_2] at h
    exact h
  obtain ⟨w, hw⟩ : ∃ w, w = geodesicPoint x (t • u) s := ⟨_, rfl⟩
  have hweqImpl : w = (1 - s).toNNReal • x ⊞₂ u := by
    rw [hw, toNNRealIdentity_2 x (t • u) hs, smul_smul]
    congr 1
    rw [show s.toNNReal * t = 1 by rw [ht, ← hσ]; exact mul_inv_cancel₀ algebraMapInProof_146, one_smul]
  have hwmImpl : w.firstMoment = 0 := by rw [hweqImpl, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, hx, hu]; ring
  have hAddIdentityIdentity_2 : (x ⊞₂ u).firstMoment = 0 := by rw [L2Filtration.addIdentity, hx, hu]; ring
  have hwx : dist x w ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesicPoint_le x (t • u) x hs
    rw [dist_self, ← hw] at h
    nlinarith [h]
  have hwt : dist (t • u) w ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := dist_sq_geodesicPoint_le x (t • u) (t • u) hs
    rw [dist_self, dist_comm (t • u) x, ← hw] at h
    nlinarith [h]
  have hMulLeSub : dist (v.isUnitIffEval w) (v.isUnitIffEval x) ^ 2 ≤ s ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.integralIdentityIdentity w x).1
    rw [xIdentity_3 hwmImpl, xIdentity_3 hx, dist_comm w x] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hPowBound_97 : dist (v.isUnitIffEval w) (v.isUnitIffEval (t • u)) ^ 2 ≤ (1 - s) ^ 2 * dist x (t • u) ^ 2 := by
    have h := (v.integralIdentityIdentity w (t • u)).1
    rw [xIdentity_3 hwmImpl, xIdentity_3 hmuImpl, dist_comm w (t • u)] at h
    have := pow_le_pow_left₀ dist_nonneg h 2
    linarith
  have hwp : dist (v.isUnitIffEval w) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s) ^ 2 ≤ radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x := by
    have h := dist_sq_geodesicPoint_le (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) (v.isUnitIffEval w) hs
    have h1s : 0 ≤ 1 - s := by linarith
    have k1Impl := mul_le_mul_of_nonneg_left hMulLeSub h1s
    have k2Impl := mul_le_mul_of_nonneg_left hPowBound_97 hs0.le
    have h1 : 0 ≤ s * (1 - s) := mul_nonneg hs0.le h1s
    have k3 := mul_le_mul_of_nonneg_left hMatrixBound h1
    have h3 : 0 ≤ radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x := by positivity
    have k4 : 0 ≤ s * s * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) := by positivity
    have hidImpl : s * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) = radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x := by
      have : s * (2 * t * polynomialMvPolynomial_2 v u x) = 2 * polynomialMvPolynomial_2 v u x * (t * s) := by ring
      rw [mul_add, this, htsImpl]; ring
    calc dist (v.isUnitIffEval w) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s) ^ 2
        ≤ (1 - s) * dist (v.isUnitIffEval w) (v.isUnitIffEval x) ^ 2 + s * dist (v.isUnitIffEval w) (v.isUnitIffEval (t • u)) ^ 2 -
            s * (1 - s) * dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) ^ 2 := h
      _ ≤ (1 - s) * (s ^ 2 * dist x (t • u) ^ 2) + s * ((1 - s) ^ 2 * dist x (t • u) ^ 2) -
            s * (1 - s) * dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) ^ 2 := by linarith
      _ = s * (1 - s) * (dist x (t • u) ^ 2 - dist (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) ^ 2) := by ring
      _ ≤ s * (1 - s) * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) := k3
      _ = s * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) - s * s * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) := by ring
      _ ≤ s * (radius x ^ 2 + 2 * t * polynomialMvPolynomial_2 v u x) := by linarith
      _ = radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x := hidImpl
  have hvp : v.integralIdentity (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s) = 0 :=
    (v.integralIdentityIdentity_5.convex (v.isUnitIffEval x) ⟨v.integralIdentityMem x, hvx⟩ (v.isUnitIffEval (t • u)) ⟨v.integralIdentityMem (t • u), hvt⟩ s hs).2
  have hvw : v.integralIdentity (v.isUnitIffEval w) = 0 := (v.integralIdentityIdentity w w).2.1
  have hDistEqBy_22 : dist (v.isUnitIffEval w) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s) ≤ √(radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x) := by
    rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (v.isUnitIffEval w) (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s))]
    exact Real.sqrt_le_sqrt hwp
  have hny : 0 ≤ radius y := valueNonneg y
  have hbw : v.b y (geodesicPoint (v.isUnitIffEval x) (v.isUnitIffEval (t • u)) s) - radius y * √(radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x) ≤
      v.b y (v.isUnitIffEval w) := by
    have h := (abs_le.mp (subLeDist_4 v hy hvw hvp)).1
    have := mul_le_mul_of_nonneg_left hDistEqBy_22 hny
    linarith
  have hwu : dist w (x ⊞₂ u) ≤ s * radius x := by
    rw [hweqImpl]
    refine (distBound _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    have h := RadialMetricAction.dist_smul_smul_eq_abs_sub (1 - s).toNNReal 1 x
    rw [one_smul] at h
    rw [h, Real.coe_toNNReal _ (by linarith), NNReal.coe_one,
      show (1 : ℝ) - s - 1 = -s by ring, abs_neg, abs_of_pos hs0]
    exact le_rfl
  have hlast : v.b y (v.isUnitIffEval w) - radius y * (s * radius x) ≤ v.b y (v.isUnitIffEval (x ⊞₂ u)) := by
    have hv2Impl : v.integralIdentity (v.isUnitIffEval (x ⊞₂ u)) = 0 := (v.integralIdentityIdentity (x ⊞₂ u) (x ⊞₂ u)).2.1
    have h := (abs_le.mp (subLeDist_4 v hy hvw hv2Impl)).2
    have hsh := (v.integralIdentityIdentity w (x ⊞₂ u)).1
    rw [xIdentity_3 hwmImpl, xIdentity_3 hAddIdentityIdentity_2] at hsh
    have := mul_le_mul_of_nonneg_left (hsh.trans hwu) hny
    linarith
  have hAlgebraMapIdentity_15 : conePairing y u ≤ s * v.b y (v.isUnitIffEval (t • u)) := by
    have h1 : conePairing y u = s * (t * conePairing y u) := by rw [← mul_assoc, mul_comm s, htsImpl, one_mul]
    rw [h1]
    exact mul_le_mul_of_nonneg_left hfarImpl hs0.le
  linarith

theorem matrixBound_12 {y x u : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) :
    v.b y (v.isUnitIffEval x) + conePairing y u - radius y * √(2 * polynomialMvPolynomial_2 v u x) ≤ v.b y (v.isUnitIffEval (x ⊞₂ u)) := by
  have hcont : Continuous fun s : ℝ => (1 - s) * v.b y (v.isUnitIffEval x) + conePairing y u -
      radius y * √(radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x) - radius y * (s * radius x) := by fun_prop
  have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have logHeightLeFinrank : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0), (1 - s) * v.b y (v.isUnitIffEval x) + conePairing y u -
      radius y * √(radius x ^ 2 * s + 2 * polynomialMvPolynomial_2 v u x) - radius y * (s * radius x) ≤ v.b y (v.isUnitIffEval (x ⊞₂ u)) := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with s hs
    exact matrixBound_191 v hy hx hu hs.1 hs.2.le
  have h := le_of_tendsto hlim logHeightLeFinrank
  have h0 : (1 - 0) * v.b y (v.isUnitIffEval x) + conePairing y u - radius y * √(radius x ^ 2 * 0 + 2 * polynomialMvPolynomial_2 v u x) -
      radius y * (0 * radius x) = v.b y (v.isUnitIffEval x) + conePairing y u - radius y * √(2 * polynomialMvPolynomial_2 v u x) := by
    rw [mul_zero, zero_add, zero_mul, mul_zero, sub_zero, sub_zero, one_mul]
  rw [h0] at h
  exact h

end ZeroFreeHalfPlane
