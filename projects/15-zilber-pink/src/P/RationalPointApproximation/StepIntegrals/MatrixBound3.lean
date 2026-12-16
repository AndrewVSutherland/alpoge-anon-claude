module

public import P.GaloisReductionEstimates.PrimeDigitCones.DigitsCore
public import P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.SubmoduleSystems.L2Filtrations.IsClosedMembership
public import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroFreeHalfPlane
open ArithmeticProofFramework RadialMetricAction

theorem resIdentity_29 {A : ArithmeticGaussianGeometry} (P : Nat.Primes) (y : A.M.F) : (A.reduceFiltration P y).shiftByNegFirstMoment = A.reduceFiltration P y.shiftByNegFirstMoment := by
  simp only [L2Filtration.shiftByNegFirstMoment, ArithmeticGaussianGeometry.resIdentity_2, ArithmeticGaussianGeometry.resIdentity_9]

theorem distBound_117 {𝔏 : Type} [CompleteRankLattice 𝔏] (v : GeometryPlace 𝔏) (y : L2Filtration 𝔏) {n n' : v.T.toLatticeSystem.X}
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

theorem matrixBound_77 {A : ArithmeticGaussianGeometry} (h : PrimesRangeCondition A) (P : Nat.Primes) (y z : A.M.F)
    (hz : (Set.range z.step).Finite) (s : ℝ≥0) :
    (A.pl P).b y ((A.pl P).isUnitIffEval (s • z)) ≤
      s * conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z).shiftByNegFirstMoment + 2 * radius y.shiftByNegFirstMoment := by
  set v := A.pl P with hvImpl
  have hm : totalRank (A.M.Sub Unit) = 1 := v.totalRank_eq_one
  set w : A.M.F := s • z with hw
  set z' : A.M.F := w.discretize 1 0 one_pos with hz'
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
  have h1 := distBound_117 v y (v.integralIdentityIdentity w w).2.1 (v.integralIdentityIdentity z' z').2.1
  have hy0 : 0 ≤ radius y.shiftByNegFirstMoment := dist_nonneg
  have h1Impl : v.b y (v.isUnitIffEval w) ≤ v.b y (v.isUnitIffEval z') + radius y.shiftByNegFirstMoment := by nlinarith
  have h2 : v.b y (v.isUnitIffEval z') ≤ conePairing (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z').shiftByNegFirstMoment := h P y z' hRangeEqBy_15 hStepIdentity_3
  have h3 := matrixLeDist (A.reduceFiltration P y).shiftByNegFirstMoment (A.reduceFiltration P z').shiftByNegFirstMoment (A.reduceFiltration P w).shiftByNegFirstMoment
  have hdr : dist (A.reduceFiltration P z').shiftByNegFirstMoment (A.reduceFiltration P w).shiftByNegFirstMoment ≤ 1 := by
    rw [resIdentity_29, resIdentity_29]
    have h4 := (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul z'.shiftByNegFirstMoment w.shiftByNegFirstMoment
    simp only [NNReal.coe_one, one_mul] at h4
    refine h4.trans ((L2Filtration.distBound_2 hm z' w).trans ?_)
    rw [dist_comm]
    exact hd
  have hnr : radius (A.reduceFiltration P y).shiftByNegFirstMoment = radius y.shiftByNegFirstMoment := by
    rw [resIdentity_29, ArithmeticGaussianGeometry.resIdentity_3]
  have hMulMemAdjoin : (A.reduceFiltration P w).shiftByNegFirstMoment = s • (A.reduceFiltration P z).shiftByNegFirstMoment := by
    rw [hw, ArithmeticGaussianGeometry.resIdentity, L2Filtration.eqOrNeFieldSimpEq]
  rw [hMulMemAdjoin, matrixIdentity_2, hnr] at h3
  rw [hMulMemAdjoin] at hdr
  have h5 := mul_le_of_le_one_right hy0 hdr
  linarith

end ZeroFreeHalfPlane
