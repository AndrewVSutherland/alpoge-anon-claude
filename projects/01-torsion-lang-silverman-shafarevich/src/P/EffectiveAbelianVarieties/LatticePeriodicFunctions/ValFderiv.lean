import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.Base
import P.EffectiveAbelianVarieties.LatticePeriodicFunctions.StarImSum
import P.EffectiveAbelianVarieties.ComplexTori.SuccNsmulTwoStepInduction
import P.EffectiveAbelianVarieties.ComplexTori.SymEvenTwo
set_option autoImplicit false

open ComplexTori.T ThetaCharacteristics.K Matrix
theorem CanonicalHeights.P.valFderiv : CanonicalHeights.AddSubgroupMatrixCondition_3 := by
  intro g h Λ W N s hl
  obtain ⟨H, hH, k⟩ := CanonicalHeights.P.SubConjIsHermitianTheory.starEqMul s.1 s.2
  replace k (a b) : (relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, e⟩ := StarDotProductStarTwoStepInductionTheory.differentiableAtGtTop s hH k
  obtain ⟨Λ', -, t⟩ := addSubgroupIff_3 s
  obtain ⟨P, hP⟩ := s.algebraMapEqAeval
  have p (z w) : relIndexIdentity (Nᴴ * H * N) z w = relIndexIdentity H (N *ᵥ z) (N *ᵥ w) := CanonicalHeights.P.SubConjIsHermitianTheory.pull H N z w
  have v (a) : Complex.exp (Real.pi / 2 * f (mapsToIdentity W a)) • periodPair 4 W (mapsToIdentity W a) = Complex.exp (Real.pi / 2 * relIndexIdentity H (mapsToIdentity W a) (mapsToIdentity W a)) • inlIdentity 4 W a := by
    rw [e, CanonicalHeights.P.SubConjIsHermitianTheory.expIdentity_5, s.inlIdentityEqPow, smul_smul, ex]
  have sumSubDistribSubEqAddNegGt : Differentiable ℂ fun z : Fin g → ℂ => N *ᵥ z := (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable
  refine ⟨Nᴴ * H * N, fun z => Complex.exp (Real.pi / 2 * f (N *ᵥ z)) • periodPair 4 W (N *ᵥ z), ⟨isHermitian_conjTranspose_mul_mul N hH,
    (((d.comp sumSubDistribSubEqAddNegGt).const_mul _).cexp).smul (t.diff.comp sumSubDistribSubEqAddNegGt), fun l m => ⟨1, norm_one, fun z => ?_⟩⟩, fun z w b b' u u' => by rw [p, ← u, ← u', k],
    fun z b u => ⟨Complex.exp (Real.pi / 2 * relIndexIdentity H (mapsToIdentity W b) (mapsToIdentity W b)), Complex.exp_ne_zero _, by beta_reduce; rw [← u]; exact v b⟩⟩
  obtain ⟨b, m, u⟩ := hl l m
  obtain ⟨l', rfl⟩ := StarDotProductStarTwoStepInductionTheory.addSubgroupIff_2 m
  obtain ⟨a, u'⟩ := P.surjective (N *ᵥ z)
  rw [hP] at u'
  beta_reduce
  rw [p, p, mulVec_add, ← u, ← u', v a, ← addIdentity_23, v, s.inlIdentityEqSym (by decide), addIdentity_23, StarDotProductStarTwoStepInductionTheory.addIdentity_80, StarDotProductStarTwoStepInductionTheory.starRingEndIdentity hH (mapsToIdentity W a) (mapsToIdentity W (weierstrassPIdentity l')), smul_smul, smul_smul, ex,
    CanonicalHeights.P.SubConjIsHermitianTheory.e2 _ _ _ (k _ _)]
