module

public import P.IntegralSubmoduleSystems.IntegralModelReduction.IntegralMatricesOverCommRings
public import P.RationalPointApproximation.StepIntegrals.MatrixBound2
public import P.GaloisReductionEstimates.FiltrationReduction.ResIdentity
public import P.GaloisReductionEstimates.FiltrationReduction.DistBound
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane.Field.PairCondition
open ArithmeticProofFramework RadialMetricAction
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : PairCondition 𝔽 O M P 𝔓} {ι : O →+* AlgebraicClosureZMod P} {R : FiniteMassSubmoduleSystem.{0} (AlgebraicClosureZMod P)}

theorem distBound_282 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) (y : L2Filtration 𝔏) {n n' : v.T.toLatticeSystem.X}
    (hn : v.integralIdentity n = 0) (hn' : v.integralIdentity n' = 0) : v.b y n ≤ v.b y n' + radius y.shiftByNegFirstMoment * dist n n' := by
  have hb0Impl : ∀ m, v.b 0 m = 0 := by
    intro m
    have h := v.distBound_13 0 m
    rw [L2Filtration.valueEqZero_42] at h
    have h0 : radius (0 : L2Filtration 𝔏) = 0 := by simp [radius]
    rw [h0, zero_mul] at h
    exact abs_nonpos_iff.mp h
  have h := ((v.integralIdentityIdentity y 0).2.2.2.2) n n' hn hn'
  rw [hb0Impl, hb0Impl, sub_zero, sub_zero, L2Filtration.valueEqZero_42] at h
  have h' : dist y.shiftByNegFirstMoment 0 = radius y.shiftByNegFirstMoment := rfl
  rw [h'] at h
  linarith [(abs_le.mp h).2]

theorem distBound_260 (Z : DepSubalgebraEndDegreeDepData B ι R) (y y' : M.F) :
    dist (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof y').shiftByNegFirstMoment ≤ dist y y' := by
  rw [← Z.resIdentity_6, ← Z.resIdentity_6]
  exact (Z.distBound_9 _ _).trans (L2Filtration.distBound_2 B.surjectiveIffValuation.totalRank_eq_one y y')

theorem resIdentity_41 (Z : DepSubalgebraEndDegreeDepData B ι R) (y : M.F) : radius (Z.resInProof y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
  rw [← Z.resIdentity_6]
  exact (Z.resIdentity_2 _).2

theorem matrixBound_279 (Z : DepSubalgebraEndDegreeDepData B ι R) (y z : M.F) (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (s • z)) ≤ s * conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment := by
  set v := B.surjectiveIffValuation with hvImpl
  have hm : totalRank (M.Sub Unit) = 1 := v.totalRank_eq_one
  set w : M.F := s • z with hw
  set z' : M.F := w.discretize 1 0 one_pos with hz'
  have hRangeEqRangeStep : (Set.range w.step).Finite := L2Filtration.rangeStep_3 hz s
  have hRangeEqBy_15 : (Set.range z'.step).Finite := by
    refine hRangeEqRangeStep.subset ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨_, (L2Filtration.inlBoundEqStep 1 0 one_pos w a).symm⟩
  have hStepIdentity_3 : ∀ a : ℝ, z'.step a = z'.step ((⌈a⌉ : ℤ) : ℝ) := by
    intro a
    simp [hz', L2Filtration.inlBoundEqStep]
  have hd : dist w z' ≤ 1 := by
    have h1 := L2Filtration.distLeMul (θ := 0) one_pos w
    rwa [hm, Real.sqrt_one, one_mul] at h1
  have hnuImpl : dist (v.isUnitIffEval w) (v.isUnitIffEval z') ≤ 1 :=
    ((v.integralIdentityIdentity w z').1).trans ((L2Filtration.distBound_2 hm w z').trans hd)
  have h1 := distBound_282 v y (v.integralIdentityIdentity w w).2.1 (v.integralIdentityIdentity z' z').2.1
  have hy0 : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
  have h1Impl : v.b y (v.isUnitIffEval w) ≤ v.b y (v.isUnitIffEval z') + radius y.shiftByNegFirstMoment := by nlinarith
  have h2 : v.b y (v.isUnitIffEval z') ≤ conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z').shiftByNegFirstMoment := matrixBound_225 Z y hRangeEqBy_15 hStepIdentity_3
  have h3 := matrixLeDist (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z').shiftByNegFirstMoment (Z.resInProof w).shiftByNegFirstMoment
  have hdr : dist (Z.resInProof z').shiftByNegFirstMoment (Z.resInProof w).shiftByNegFirstMoment ≤ 1 := by
    refine (distBound_260 Z z' w).trans ?_
    rw [dist_comm]
    exact hd
  have hMulMemAdjoin : (Z.resInProof w).shiftByNegFirstMoment = s • (Z.resInProof z).shiftByNegFirstMoment := by
    rw [hw, Z.resIdentity, L2Filtration.eqOrNeFieldSimpEq]
  rw [hMulMemAdjoin, matrixIdentity_2, resIdentity_41] at h3
  rw [hMulMemAdjoin] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

theorem matrixBound_21 (Z : DepSubalgebraEndDegreeDepData B ι R) (y z : M.F) (s : ℝ≥0) :
    B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval (s • z)) ≤ s * conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment := by
  set v := B.surjectiveIffValuation with hvImpl
  have hm : totalRank (M.Sub Unit) = 1 := v.totalRank_eq_one
  have hy0 : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
  have hs0 : (0 : ℝ) ≤ s := s.2
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K : ℝ := 2 * s * radius y.shiftByNegFirstMoment + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨z₀, hz₀, hfin⟩ := Metric.dense_iff.mp L2Filtration.denseRangeInProof z (ε / K) (div_pos hε hK0)
  have hd : dist z z₀ < ε / K := by rw [dist_comm]; exact hz₀
  have hd0Impl : 0 ≤ dist z z₀ := dist_nonneg
  have h0 := matrixBound_279 Z y z₀ hfin s
  have hnuImpl : dist (v.isUnitIffEval (s • z)) (v.isUnitIffEval (s • z₀)) ≤ s * dist z z₀ :=
    ((v.integralIdentityIdentity _ _).1).trans ((L2Filtration.distBound_2 hm _ _).trans (le_of_eq (RadialMetricAction.dist_smul_eq_mul s z z₀)))
  have h1 := distBound_282 v y (v.integralIdentityIdentity (s • z) (s • z)).2.1 (v.integralIdentityIdentity (s • z₀) (s • z₀)).2.1
  have h1Impl : v.b y (v.isUnitIffEval (s • z)) ≤ v.b y (v.isUnitIffEval (s • z₀)) + radius y.shiftByNegFirstMoment * (s * dist z z₀) :=
    by linarith [mul_le_mul_of_nonneg_left hnuImpl hy0]
  have h3 := matrixLeDist (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z₀).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment
  have hdr : dist (Z.resInProof z₀).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment ≤ dist z z₀ := by
    refine (distBound_260 Z z₀ z).trans (le_of_eq (dist_comm _ _))
  rw [resIdentity_41] at h3
  have h5 : conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z₀).shiftByNegFirstMoment ≤ conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment + radius y.shiftByNegFirstMoment * dist z z₀ := by
    have := mul_le_mul_of_nonneg_left hdr hy0
    linarith
  have h6Impl : (s : ℝ) * conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z₀).shiftByNegFirstMoment ≤
      s * conePairing (Z.resInProof y).shiftByNegFirstMoment (Z.resInProof z).shiftByNegFirstMoment + s * (radius y.shiftByNegFirstMoment * dist z z₀) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h5 hs0
  have h7 : 2 * s * radius y.shiftByNegFirstMoment * dist z z₀ ≤ ε := by
    have h8Impl : 2 * s * radius y.shiftByNegFirstMoment * dist z z₀ ≤ K * dist z z₀ :=
      mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hd0Impl
    have h9Impl : K * dist z z₀ ≤ ε := by
      have := mul_le_mul_of_nonneg_left hd.le hK0.le
      rwa [mul_div_cancel₀ _ hK0.ne'] at this
    linarith
  nlinarith [h0, h1Impl, h6Impl, h7]

end ZeroFreeHalfPlane.Field.PairCondition
