module

public import P.GaloisReductionEstimates.RationalPointHeights.SubLeMatrix
public import P.GaloisReductionEstimates.RationalPointHeights.PolynomialMvPolynomial
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinLSeries

open ZeroFreeHalfPlane ZeroFreeHalfPlane.Field ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AbsNonposIffToExtTheory

variable {h : SubmoduleMaskElimMaskData L} {c : ExtSpecSubgroupEquivToExtData h.toExt} {p : valuationSubringInProof L}

theorem subLeDist_3 (S : LamDenseIsDenseLamData h c p) (y y' : h.W.M.F) {n : S.X} (hn : S.integralIdentity n = 0) :
    |S.b y n - S.b y' n| ≤ dist y y' * dist n L2Point.o := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have key := (S.surjectiveIffValuation.integralIdentityIdentity y y').2.2.2.2 n L2Point.o hn S.surjectiveIffValuation.integralIdentityEqZero
  rw [S.surjectiveIffValuation.valueEqZero_16, S.surjectiveIffValuation.valueEqZero_16, sub_zero, sub_zero] at key
  exact key.trans (mul_le_mul_of_nonneg_right (ArithmeticProofFramework.L2Filtration.distBound_2 hENNRealGt y y') dist_nonneg)

theorem subMassEq (S : LamDenseIsDenseLamData h c p) (y : h.W.M.F) {n : S.X} (hn : S.integralIdentity n = 0) : S.b y.shiftByNegFirstMoment n = S.b y n := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have key := (S.surjectiveIffValuation.integralIdentityIdentity y.shiftByNegFirstMoment y).2.2.2.2 n L2Point.o hn S.surjectiveIffValuation.integralIdentityEqZero
  rw [S.surjectiveIffValuation.valueEqZero_16, S.surjectiveIffValuation.valueEqZero_16, sub_zero, sub_zero, ArithmeticProofFramework.L2Filtration.midEq hENNRealGt, dist_self, zero_mul] at key
  have := abs_nonpos_iff.mp key
  change S.surjectiveIffValuation.b y.shiftByNegFirstMoment n = S.surjectiveIffValuation.b y n
  linarith

theorem distLeSubmoduleSubfield (S : LamDenseIsDenseLamData h c p) {yp yh submoduleSubfield_4 fa p₁ : h.W.M.F} {n : S.X} (hn : S.integralIdentity n = 0) :
    S.b yh n + S.b fa n - S.b (yh ⊞₂ fa) n -
        (2 * dist yp yh + 2 * dist submoduleSubfield_4 fa + dist p₁ (yp ⊞₂ submoduleSubfield_4)) * dist n L2Point.o ≤
      S.b yp n + S.b submoduleSubfield_4 n - S.b p₁ n := by
  have e1 := subLeDist_3 S yp yh hn
  have e2 := subLeDist_3 S submoduleSubfield_4 fa hn
  have e3Impl := subLeDist_3 S p₁ (yh ⊞₂ fa) hn
  have hd : dist p₁ (yh ⊞₂ fa) ≤ dist p₁ (yp ⊞₂ submoduleSubfield_4) + (dist yp yh + dist submoduleSubfield_4 fa) := by
    have := dist_triangle p₁ (yp ⊞₂ submoduleSubfield_4) (yh ⊞₂ fa)
    have := distBound yp submoduleSubfield_4 yh fa
    linarith
  have hn0Impl : 0 ≤ dist n L2Point.o := dist_nonneg
  have hm := mul_le_mul_of_nonneg_right hd hn0Impl
  rw [abs_le] at e1 e2 e3Impl
  nlinarith [e1.1, e1.2, e2.1, e2.2, e3Impl.1, e3Impl.2, hm]

theorem matrixLeSubmoduleSubfield (S : LamDenseIsDenseLamData h c p) {yp yh submoduleSubfield_4 fa F p₁ p₂ y₂ : h.W.M.F} (t ρ : ℝ≥0) (hρ : 0 < ρ)
    (h2 : yh.firstMoment = 0) (h4 : fa.firstMoment = 0) (hF : F.firstMoment = 0) (h6Impl : p₂.firstMoment = 0) :
    S.b yh (S.isUnitIffEval (t • F)) + S.b fa (S.isUnitIffEval (t • F)) -
        t * (conePairing (yh ⊞₂ fa) F + radius (yh ⊞₂ fa) ^ 2 / (2 * ρ)) -
        (2 * dist yp yh + 2 * dist submoduleSubfield_4 fa + dist p₁ (yp ⊞₂ submoduleSubfield_4) + dist p₂ (p₁ ⊞₂ y₂) + 2 * dist y₂ (ρ • F)) *
          (t * radius F) ≤
      S.b yp (S.isUnitIffEval (t • F)) + S.b submoduleSubfield_4 (S.isUnitIffEval (t • F)) - (S.b p₂ (S.isUnitIffEval (t • F)) - S.b y₂ (S.isUnitIffEval (t • F))) := by
  have hENNRealGt : ArithmeticProofFramework.totalRank (h.W.M.Sub Unit) = 1 := by rw [FiniteMassSubmoduleSystem.matrixEqRange]; exact h.W.mass
  have hz : (yh ⊞₂ fa).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.addIdentity, h2, h4, add_zero]
  have hn : S.integralIdentity (S.isUnitIffEval (t • F)) = 0 := (S.surjectiveIffValuation.integralIdentityIdentity (t • F) (t • F)).2.1
  have htF : (t • F).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hF, mul_zero]
  have toWInProof : (ρ • F).firstMoment = 0 := by rw [ArithmeticProofFramework.L2Filtration.mulIdentity_2, hF, mul_zero]
  have hdn : dist (S.isUnitIffEval (t • F)) L2Point.o = t * radius F := by
    have h0 := S.surjectiveIffValuation.distIdentity_5 (t • F)
    rw [ZeroFreeHalfPlane.xIdentity_3 htF, valuationIdentity_3] at h0
    exact h0
  have e1 : |S.b yp (S.isUnitIffEval (t • F)) - S.b yh (S.isUnitIffEval (t • F))| ≤ dist yp yh * (t * radius F) := by
    rw [← hdn]; exact subLeDist_3 S yp yh hn
  have e2 : |S.b submoduleSubfield_4 (S.isUnitIffEval (t • F)) - S.b fa (S.isUnitIffEval (t • F))| ≤ dist submoduleSubfield_4 fa * (t * radius F) := by
    rw [← hdn]; exact subLeDist_3 S submoduleSubfield_4 fa hn
  have ratFuncEqTop := LamDenseIsDenseLamData.subLeMatrix_7 S t ρ hρ hF hz h6Impl (ArithmeticProofFramework.L2Filtration.valueEqZero_13 hENNRealGt y₂)
  rw [subMassEq S y₂ hn] at ratFuncEqTop
  have hy₂ : dist y₂.shiftByNegFirstMoment (ρ • F) ≤ dist y₂ (ρ • F) := by
    have := ArithmeticProofFramework.L2Filtration.distBound_2 hENNRealGt y₂ (ρ • F)
    rwa [ZeroFreeHalfPlane.xIdentity_3 toWInProof] at this
  have hd : dist p₂ ((yh ⊞₂ fa) ⊞₂ ρ • F) ≤
      dist p₂ (p₁ ⊞₂ y₂) + (dist p₁ (yp ⊞₂ submoduleSubfield_4) + (dist yp yh + dist submoduleSubfield_4 fa) + dist y₂ (ρ • F)) := by
    have := dist_triangle p₂ (p₁ ⊞₂ y₂) ((yh ⊞₂ fa) ⊞₂ ρ • F)
    have := distBound p₁ y₂ (yh ⊞₂ fa) (ρ • F)
    have := dist_triangle p₁ (yp ⊞₂ submoduleSubfield_4) (yh ⊞₂ fa)
    have := distBound yp submoduleSubfield_4 yh fa
    linarith
  have hn0Impl : 0 ≤ (t : ℝ) * radius F := mul_nonneg t.2 (valueNonneg _)
  have hm := mul_le_mul_of_nonneg_left hd hn0Impl
  have hm2Impl := mul_le_mul_of_nonneg_left hy₂ hn0Impl
  rw [abs_le] at e1 e2
  nlinarith [e1.1, e1.2, e2.1, e2.2, ratFuncEqTop, hm, hm2Impl]

end AbsNonposIffToExtTheory

end ArtinLSeries
