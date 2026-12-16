module

public import P.GaloisReductionEstimates.CoordinateRenamings.MatrixBound2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction IsCompleteCAT0

variable {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏)

theorem distBound_187 (y u : L2Filtration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • y) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h1 := RadialMetricAction.integrableOnEqIoi (t • (y ⊞₂ u)) ((2 * t) • y)
  rw [RadialMetricAction.valuationIdentity_3, RadialMetricAction.valuationIdentity_3, RadialMetricAction.matrixIdentity_9, mul_pow, mul_pow, RadialMetricAction.powEqMatrix] at h1
  have h2 := RadialMetricAction.matrixBound y y u
  rw [RadialMetricAction.matrixEqPow] at h2
  have h3 : conePairing (y ⊞₂ u) y = conePairing y (y ⊞₂ u) := RadialMetricAction.matrixIdentity _ _
  have h4 := RadialMetricAction.integrableOnEqIoi y u
  have ht : (0 : ℝ) ≤ t := t.2
  push_cast at h1
  rw [h1, h4, h3]
  nlinarith [mul_nonneg (mul_nonneg ht ht) (sub_nonneg.mpr h2)]

theorem distBound_247 (y u : L2Filtration 𝔏) (t : ℝ≥0) :
    dist (t • (y ⊞₂ u)) ((2 * t) • u) ^ 2 ≤ (t : ℝ) ^ 2 * dist y u ^ 2 := by
  have h := distBound_187 u y t
  rwa [RadialMetricAction.boxMidIdentityEq u y, dist_comm u y] at h

theorem xNonpos {X P Q T D : ℝ} (h : X ≤ (1 - 1 / 2) * P + 1 / 2 * Q - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (hP : P ≤ T ^ 2 * D ^ 2) (hQ : Q ≤ T ^ 2 * D ^ 2) : X ≤ 0 := by
  nlinarith

theorem mLePow_5 {M A₁ A₂ N T a b c D w b₁ b₂ : ℝ}
    (hnp : M ≤ (1 - 1 / 2) * A₁ + 1 / 2 * A₂ - 1 / 2 * (1 - 1 / 2) * (2 * T * D) ^ 2)
    (h₁ : A₁ ≤ N + (2 * T * a) ^ 2 - 2 * (2 * T * b₁)) (h₂ : A₂ ≤ N + (2 * T * b) ^ 2 - 2 * (2 * T * b₂))
    (hD : D ^ 2 = a ^ 2 + b ^ 2 - 2 * c) (hW : w ^ 2 = a ^ 2 + b ^ 2 + 2 * c) :
    M ≤ N + T ^ 2 * w ^ 2 - 2 * T * (b₁ + b₂) := by
  nlinarith

theorem mulLePow_79 {r d N t B S : ℝ} (hr : 0 < r) (h1 : (t * r ^ 2 - B) ^ 2 ≤ (r * d) ^ 2)
    (hcoordEach : d ^ 2 ≤ N ^ 2 + t ^ 2 * r ^ 2 - 2 * t * S) : 2 * t * (S - B) ≤ N ^ 2 := by
  have famZMod_34 := mul_le_mul_of_nonneg_left hcoordEach (sq_nonneg r)
  have h2 : r ^ 2 * (2 * t * (S - B)) ≤ r ^ 2 * N ^ 2 := by nlinarith [sq_nonneg B]
  exact le_of_mul_le_mul_left h2 (by positivity)

theorem addLeDist_2 {y u : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hu : u.firstMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.isUnitIffEval (t • y)) (v.isUnitIffEval (t • u)) = t * dist y u) {n : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) (t : ℝ≥0) (ht : 0 < t)
    (hA : radius (y ⊞₂ u) * dist n L2Point.o ≤ t * radius (y ⊞₂ u) ^ 2) :
    2 * t * (v.b y n + v.b u n - v.b (y ⊞₂ u) n) ≤ dist n L2Point.o ^ 2 := by
  set w := y ⊞₂ u with starInProof_8
  have hw : w.firstMoment = 0 := by rw [starInProof_8, L2Filtration.addIdentity, hy, hu, add_zero]
  have hm : (t • w).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hw, mul_zero]
  have ha : ((2 * t) • y).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hy, mul_zero]
  have ha' : ((2 * t) • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have htrImpl : (0 : ℝ) < t := ht
  set D0Impl := dist y u
  set a := v.isUnitIffEval ((2 * t) • y)
  set a' := v.isUnitIffEval ((2 * t) • u)
  set m := v.isUnitIffEval (t • w)
  have charZeroSubEqZero : dist m a ^ 2 ≤ (t : ℝ) ^ 2 * D0Impl ^ 2 := by
    have h := (v.integralIdentityIdentity (t • w) ((2 * t) • y)).1
    rw [xIdentity_3 hm, xIdentity_3 ha] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (distBound_187 y u t)
  have hDistEqBy_6 : dist m a' ^ 2 ≤ (t : ℝ) ^ 2 * D0Impl ^ 2 := by
    have h := (v.integralIdentityIdentity (t • w) ((2 * t) • u)).1
    rw [xIdentity_3 hm, xIdentity_3 ha'] at h
    exact (pow_le_pow_left₀ dist_nonneg h 2).trans (distBound_247 y u t)
  have haaImpl : dist a a' = 2 * t * D0Impl := by
    have h := hiso (2 * t)
    push_cast at h
    exact h
  have hExpBound_9 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := geodesicPoint a a' (1 / 2)
  have hmp : dist m p = 0 := by
    have h := dist_sq_geodesicPoint_le a a' m hExpBound_9
    rw [haaImpl] at h
    have h0 : dist m p ^ 2 ≤ 0 := xNonpos h charZeroSubEqZero hDistEqBy_6
    have hsq : dist m p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hMinpolyIdentity_9 : m = p := dist_eq_zero.mp hmp
  have hnp := dist_sq_geodesicPoint_le a a' n hExpBound_9
  rw [show geodesicPoint a a' (1 / 2) = m from hMinpolyIdentity_9.symm, haaImpl] at hnp
  have hba := (v.matrixEqDist ((2 * t) • y) ((2 * t) • y)).2 n hn
  have hbaImpl := (v.matrixEqDist ((2 * t) • u) ((2 * t) • u)).2 n hn
  have hby : v.b ((2 * t) • y) n = (2 * t : ℝ≥0) * v.b y n := by
    have := v.natAbsEqMul (2 * t) 0 y n
    rwa [L2Filtration.natAbsEqX] at this
  have hbu : v.b ((2 * t) • u) n = (2 * t : ℝ≥0) * v.b u n := by
    have := v.natAbsEqMul (2 * t) 0 u n
    rwa [L2Filtration.natAbsEqX] at this
  rw [xIdentity_3 ha, RadialMetricAction.valuationIdentity_3, hby] at hba
  rw [xIdentity_3 ha', RadialMetricAction.valuationIdentity_3, hbu] at hbaImpl
  push_cast at hba hbaImpl
  have hD0 := RadialMetricAction.integrableOnEqIoi y u
  have hW := RadialMetricAction.powEqMatrix y u
  rw [← starInProof_8] at hW
  have hcoordEach : dist n m ^ 2 ≤ dist n L2Point.o ^ 2 + (t : ℝ) ^ 2 * radius w ^ 2 -
      2 * t * (v.b y n + v.b u n) := mLePow_5 hnp hba hbaImpl hD0 hW
  have hvm : v.integralIdentity m = 0 := (v.integralIdentityIdentity (t • w) (t • w)).2.1
  have hDist_8 := subLeDist_4 v hw hn hvm
  have FrCondition := (v.matrixEqDist w (t • w)).1
  rw [xIdentity_3 hw, xIdentity_3 hm, RadialMetricAction.matrixIdentity_2, RadialMetricAction.matrixEqPow] at FrCondition
  have NumberFieldLamCondition : (t : ℝ) * radius w ^ 2 - v.b w n ≤ radius w * dist n m := by
    have := (abs_le.mp hDist_8).1
    linarith
  have hscalarImpl := v.distBound_13 w n
  rw [xIdentity_3 hw] at hscalarImpl
  have hr0 := RadialMetricAction.valueNonneg w
  have hd0Impl : 0 ≤ dist n m := dist_nonneg
  rcases hr0.lt_or_eq with hr | hr
  · have hA0Impl : 0 ≤ (t : ℝ) * radius w ^ 2 - v.b w n := by
      have := (abs_le.mp hscalarImpl).2
      linarith
    have h1 : ((t : ℝ) * radius w ^ 2 - v.b w n) ^ 2 ≤ (radius w * dist n m) ^ 2 := pow_le_pow_left₀ hA0Impl NumberFieldLamCondition 2
    exact mulLePow_79 hr h1 hcoordEach
  · have hB : v.b w n = 0 := by
      rw [← hr, zero_mul] at hscalarImpl
      exact abs_nonpos_iff.mp hscalarImpl
    rw [← hr] at hcoordEach
    rw [hB]
    nlinarith [sq_nonneg (dist n m)]

theorem addBound_73 {y u : L2Filtration 𝔏} (hy : y.firstMoment = 0) (hu : u.firstMoment = 0)
    (hiso : ∀ t : ℝ≥0, dist (v.isUnitIffEval (t • y)) (v.isUnitIffEval (t • u)) = t * dist y u) {n : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) : v.b y n + v.b u n ≤ v.b (y ⊞₂ u) n := by
  by_contra hlt
  push_neg at hlt
  set δ := v.b y n + v.b u n - v.b (y ⊞₂ u) n with hδ
  have hValueNonneg : 0 < δ := by rw [hδ]; linarith
  set N := dist n L2Point.o
  set r := radius (y ⊞₂ u)
  have inlInr : 0 ≤ N := dist_nonneg
  have hr0 : 0 ≤ r := RadialMetricAction.valueNonneg _
  set T : ℝ := N / r + N ^ 2 / δ + 1
  have coefficientNormInProof : 1 ≤ T := by
    have : 0 ≤ N / r := div_nonneg inlInr hr0
    have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) hValueNonneg.le
    linarith
  have hT0Impl : (0 : ℝ) ≤ T := by linarith
  have hA : r * N ≤ T * r ^ 2 := by
    rcases hr0.lt_or_eq with hr | hr
    · have h1 : N / r * r ^ 2 = r * N := by field_simp
      have h2 : 0 ≤ (N ^ 2 / δ + 1) * r ^ 2 := by
        have : 0 ≤ N ^ 2 / δ := div_nonneg (sq_nonneg N) hValueNonneg.le
        positivity
      nlinarith
    · rw [← hr]; simp
  have hstepImpl := addLeDist_2 v hy hu hiso hn ⟨T, hT0Impl⟩ (by show (0 : ℝ) < T; linarith) hA
  change 2 * T * δ ≤ N ^ 2 at hstepImpl
  have hPowEqFieldSimp_2 : N ^ 2 / δ * δ = N ^ 2 := by field_simp
  have : 2 * T * δ ≥ 2 * (N ^ 2 / δ + 1) * δ := by
    have : N / r * δ ≥ 0 := mul_nonneg (div_nonneg inlInr hr0) hValueNonneg.le
    nlinarith
  nlinarith [sq_nonneg N]

theorem distIdentity_137 {x u u' : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu' : u'.firstMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : dist (v.isUnitIffEval u) (v.isUnitIffEval u') = dist u u') (hip : conePairing x u + conePairing x u' = 0) :
    polynomialMvPolynomial_2 v u x = 0 ∧ dist (v.isUnitIffEval x) (v.isUnitIffEval u) = dist x u := by
  have e1 := RadialMetricAction.matrixBound u u u'
  have e2 := RadialMetricAction.matrixBound u' u u'
  have e3Impl := RadialMetricAction.powEqMatrix u u'
  rw [hsum, RadialMetricAction.matrixEqZero] at e1 e2
  rw [hsum, RadialMetricAction.valueEqZero_8] at e3Impl
  rw [RadialMetricAction.matrixEqPow] at e1
  rw [RadialMetricAction.matrixEqPow, RadialMetricAction.matrixIdentity u' u] at e2
  have r1 : radius u ^ 2 = - conePairing u u' := by nlinarith
  have r2 : radius u' ^ 2 = - conePairing u u' := by nlinarith
  have hD := RadialMetricAction.integrableOnEqIoi u u'
  have hExpBound_9 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set p := geodesicPoint (v.isUnitIffEval u) (v.isUnitIffEval u') (1 / 2)
  have hopImpl : dist L2Point.o p = 0 := by
    have h := dist_sq_geodesicPoint_le (v.isUnitIffEval u) (v.isUnitIffEval u') L2Point.o hExpBound_9
    rw [dist_comm L2Point.o (v.isUnitIffEval u), dist_comm L2Point.o (v.isUnitIffEval u'), v.distIdentity_5, v.distIdentity_5,
      xIdentity_3 hu, xIdentity_3 hu', hiso] at h
    have h0 : dist L2Point.o p ^ 2 ≤ 0 := by nlinarith
    have hsq : dist L2Point.o p ^ 2 = 0 := le_antisymm h0 (sq_nonneg _)
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hsq
  have hpo : p = L2Point.o := (dist_eq_zero.mp hopImpl).symm
  have hcnImpl := dist_sq_geodesicPoint_le (v.isUnitIffEval u) (v.isUnitIffEval u') (v.isUnitIffEval x) hExpBound_9
  rw [show geodesicPoint (v.isUnitIffEval u) (v.isUnitIffEval u') (1 / 2) = L2Point.o from hpo, v.distIdentity_5, xIdentity_3 hx, hiso] at hcnImpl
  have hs' : dist (v.isUnitIffEval x) (v.isUnitIffEval u') ^ 2 ≤ dist x u' ^ 2 := by
    have h := (v.integralIdentityIdentity x u').1
    rw [xIdentity_3 hx, xIdentity_3 hu'] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have hs : dist (v.isUnitIffEval x) (v.isUnitIffEval u) ≤ dist x u := by
    have h := (v.integralIdentityIdentity x u).1
    rwa [xIdentity_3 hx, xIdentity_3 hu] at h
  have hxu := RadialMetricAction.integrableOnEqIoi x u
  have hIsUnitEqHxu := RadialMetricAction.integrableOnEqIoi x u'
  have hlowImpl : dist x u ^ 2 ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval u) ^ 2 := by nlinarith
  have heq : dist (v.isUnitIffEval x) (v.isUnitIffEval u) = dist x u := by
    have h0 : 0 ≤ dist (v.isUnitIffEval x) (v.isUnitIffEval u) := dist_nonneg
    have h1 : 0 ≤ dist x u := dist_nonneg
    nlinarith [sq_nonneg (dist (v.isUnitIffEval x) (v.isUnitIffEval u) - dist x u)]
  refine ⟨?_, heq⟩
  have hb := (v.matrixEqDist u u).2 (v.isUnitIffEval x) (v.integralIdentityIdentity x x).2.1
  rw [v.distIdentity_5, xIdentity_3 hx, xIdentity_3 hu, heq] at hb
  have hnn := valueNonneg_28 v hu hx
  have hc := RadialMetricAction.matrixIdentity x u
  unfold polynomialMvPolynomial_2 at hnn ⊢
  apply le_antisymm _ hnn
  nlinarith

theorem distIdentity_128 {x u u' : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu' : u'.firstMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.isUnitIffEval (t • u)) (v.isUnitIffEval (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    polynomialMvPolynomial_2 v u x = 0 ∧ dist (v.isUnitIffEval x) (v.isUnitIffEval u) = dist x u := by
  have h1 := hiso 1
  simp only [one_smul, NNReal.coe_one, one_mul] at h1
  exact distIdentity_137 v hx hu hu' hsum h1 hip

theorem addBound_48 {x u u' : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu' : u'.firstMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.isUnitIffEval (t • u)) (v.isUnitIffEval (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) {n : v.T.toLatticeSystem.X} (hn : v.integralIdentity n = 0) :
    v.b x n + v.b u n ≤ v.b (x ⊞₂ u) n := by
  refine addBound_73 v hx hu (fun t => ?_) hn
  have htx : (t • x).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hx, mul_zero]
  have htu : (t • u).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu, mul_zero]
  have hUpdateIdentity : (t • u').firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, hu', mul_zero]
  have hs : t • u ⊞₂ t • u' = 0 := by rw [← RadialMetricAction.boxIdentity, hsum, RadialMetricAction.valueEqZero_10]
  have hi : dist (v.isUnitIffEval (t • u)) (v.isUnitIffEval (t • u')) = dist (t • u) (t • u') := by
    rw [hiso t, RadialMetricAction.distIdentity]
  have hp : conePairing (t • x) (t • u) + conePairing (t • x) (t • u') = 0 := by
    rw [RadialMetricAction.matrixIdentity_9, RadialMetricAction.matrixIdentity_9, ← mul_add, hip, mul_zero]
  rw [(distIdentity_137 v htx htu hUpdateIdentity hs hi hp).2, RadialMetricAction.distIdentity]

theorem matrixBound_7 {x u u' y : L2Filtration 𝔏} (hx : x.firstMoment = 0) (hu : u.firstMoment = 0) (hu' : u'.firstMoment = 0) (hy : y.firstMoment = 0)
    (hsum : u ⊞₂ u' = 0) (hiso : ∀ t : ℝ≥0, dist (v.isUnitIffEval (t • u)) (v.isUnitIffEval (t • u')) = t * dist u u')
    (hip : conePairing x u + conePairing x u' = 0) :
    v.b y (v.isUnitIffEval x) + conePairing y u ≤ v.b y (v.isUnitIffEval (x ⊞₂ u)) := by
  have h0 := (distIdentity_128 v hx hu hu' hsum hiso hip).1
  have h := matrixBound_12 v hy hx hu
  rw [h0, mul_zero, Real.sqrt_zero, mul_zero, sub_zero] at h
  exact h

end ZeroFreeHalfPlane
