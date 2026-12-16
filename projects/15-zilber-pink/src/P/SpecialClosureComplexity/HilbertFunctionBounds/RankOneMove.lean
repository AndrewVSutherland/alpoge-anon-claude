import P.SpecialClosureComplexity.HilbertFunctionBounds.SubMembershipCondition
import P.SpecialClosureComplexity.AdicRootDecompositions.ArithmeticAction
import P.InvariantKernelsAndNorms.RootOfUnityAverages.NhdsCondition

set_option autoImplicit false
noncomputable section
namespace PureShimura.SpecialClosureComplexity.RankOneInvMulEqIffEqMulTheory
open Matrix

theorem detNePow (ad : AdicIndexBounds.SubsemiringDepAevalIffCondition) : SubMembershipCondition_4 := fun D _ β m ω c =>
  ((AdicIndexBounds.WeilRestrictionEmbeddings.iffSubmoduleMemIInf.1 ((((ad D).2.1 3 _ (by norm_num)).2 dvd_rfl).1 ⟨β, m, rfl⟩).1.1).2 ω c).symm

theorem move (tr : InvariantKernel.FlipClosedCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) : SubgroupMemPtsCondition_3 := by
  intro D y₁ m
  have e := connectedComponentInEqEq_2 D y₁ m
  obtain ⟨-, -, -, h, j, -, j1Impl, j2Impl, hValuationSubringGtPowerSeries⟩ := tr (connectedComponentInSubset_2 D y₁ m) D (1 : FlipCondition D.n ℝ) ⟨rank_one.trans (Fintype.card_fin _), rfl,
    fun x : MatrixMvPolynomialCondition D.n ℝ => show (1 : FlipCondition D.n ℝ) * PureShimura.ad D.L ℝ x = PureShimura.ad D.L ℝ ((1 : FlipCondition D.n ℝ) *ᵥ x) * (1 : FlipCondition D.n ℝ) by simp, (congrArg (· ∈ D.X) (one_mulVec y₁)).mpr m⟩
  obtain ⟨𝓜, M⟩ := (mulBoundInProof (connectedComponentInSubset_2 D y₁ m)).1
  have z (y) (p : y ∈ D.X) : j y ≠ 0 := fun z => by
    obtain ⟨C, c, g, -⟩ := (cn (connectedComponentInSubset_2 D y₁ m)).2.2.2.2
    exact (g y (e.ge p)).1.ne (by rw [← (j2Impl y (e.ge p)).1, z]; simp)
  refine ⟨fun y => (j y)⁻¹, fun y p => inv_ne_zero (z y p), fun Γ l k f a => ⟨(M _).1 (mul_mem (pow_mem ((M _).2 j1Impl) k) ((M f).2
    ⟨(show (fun x => f ((1 : FlipCondition D.n ℝ) *ᵥ x)) = f from funext fun x => congrArg f (one_mulVec x)) ▸ (h f).1 a.1.1, e.symm ▸ a.1.2⟩)),
    fun (γ : memPts D.n) g (y : MatrixMvPolynomialCondition D.n ℝ) p => ?_⟩⟩
  have r := (cn D).2.2.1 γ (((lv D 3).1 γ).1 (l g)).1
  have hPowerSeriesGt (h : FlipCondition D.n ℝ) (r : AutomorphicForms.StarCastGtCondition D h) (G : FlipCondition D.n ℂ) (s : h.map Complex.ofReal = G) :
      D.castGt G y * j y = j (h *ᵥ y) * (connectedComponentInSubset_2 D y₁ m).castGt G y := by
    subst s
    exact (congrArg (fun x => InvariantKernel.mvPolynomialInProof_22 D h x * j y) (one_mulVec y)).symm.trans
      ((hValuationSubringGtPowerSeries h h (show h * (1 : FlipCondition D.n ℝ) = (1 : FlipCondition D.n ℝ) * h by simp)).2.2 r y p)
  have q := (inv_mul_eq_iff_eq_mul₀ (z _ (r.2 y (e.le p)))).2 (((eq_mul_inv_iff_mul_eq₀ (z y (e.le p))).2
    (hPowerSeriesGt _ r (γ.1.map (Int.cast : ℤ → ℂ)) (Matrix.ext fun _ _ => Complex.ofReal_intCast _))).trans (mul_assoc _ _ _))
  exact (congrArg ((j (arithmeticAction γ y))⁻¹ ^ k * ·) (a.2 γ g y (e.le p))).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * f y)
    ((mul_pow _ _ k).symm.trans ((congrArg (· ^ k) q).trans (mul_pow _ _ k)))).trans (mul_assoc _ _ _)))

theorem isLocalRingIffValuation (hc : Lie.PtsBijOnCondition) (co : Lie.TailGtPolynomialCondition) (ad : AdicIndexBounds.SubsemiringDepAevalIffCondition) (tr : InvariantKernel.FlipClosedCondition) (cn : AutomorphicForms.BasisAevalIdentityCondition) (mulBoundInProof : AutomorphicForms.SubalgebraCastGtCondition) (lv : F.CanonicalHeightsImpl) : SubmoduleSubMembershipCondition :=
  aevalIffHX hc co (move tr cn mulBoundInProof lv) (injInjectiveMatrix hc co (detNePow ad))
end PureShimura.SpecialClosureComplexity.RankOneInvMulEqIffEqMulTheory
