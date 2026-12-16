import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.Chart
import P.InvariantKernelsAndNorms.PolynomialGrowthBounds.CoeNoIndex
import P.InvariantKernelsAndNorms.SymplecticHeckeMatrices.ForallImpCoe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.SizeBounds.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.InvariantKernel.U
open Matrix Complex
open SiegelModularVarieties (Pt matrixSymplecticGroup idealMvPowerSeries_2 pNeEval ofRealIdentity matrixInProof_36 toR SubringIsHomogeneousOneData coefficientNormInProof_2 zmultiplesInProof matrixInProof_17 spanBound)
open W (matrixInProof_6 aevalIff_2 subgroupRingAut idealEqLog IsStarProjectionCondition)
open AutomorphicForms (cardEqT adjoinEqA)
open AutomorphicForms.Y (grw arithmeticActionImage trdegIdentity mulIdentity_6 gam)
open AutomorphicForms.P (mulEqArithmeticAction)
open R (continuousLinearMapProj_2 castInProof_3)
open H (auImpl Yv G TopIsAlgebraicCondition matrixZModEqEval valuePos_19 oneBound_33)
open N (ComapIdentitySubmoduleCondition)
open FixedLocusForms.ModCastBetaReduceTheory (arithmeticActionIff subgroupEquiv_2)
open scoped N.endInProof
variable {D : Dt} {g B M p b k Y : ℕ} {q : ℚ} {r : Fin D.n → matrixSymplecticGroup g ℚ} {τ : MatrixMvPolynomialCondition D.n ℝ → Pt g} {x y : MatrixMvPolynomialCondition D.n ℝ} {𝒥 f : MatrixMvPolynomialCondition D.n ℝ → ℂ}
  {Γ : Subgroup (memPts D.n)} {S : Matrix (idealMvPowerSeries_2 g) (Fin g) ℝ}
variable (h : submonoidEnd_2 D 1 r τ B q)
include h
variable (polynomialMvPolynomial : intermediateFieldInProof D 1 τ p b 𝒥)
include polynomialMvPolynomial
omit h polynomialMvPolynomial
theorem instMaxImpRight (boundedDegreePolynomial : PureShimuraBounds.SizeBounds.SubringBaseCondition) (fractionRingAlgebraMap : PureShimuraBounds.SizeBounds.SubmoduleIsHomogeneousCondition) (lw : PureShimuraBounds.SizeBounds.EtaleCoordinatesIsOpenCondition) (red : SubmoduleIsHomogeneousCondition) (sg : AnalyticAtFderivCondition) (up : MvPolynomialTopCondition_31) : MvPolynomialSubringCondition_7 := fun g => (lw g).instMaxInProof fun M₀ =>
    And.imp_right fun lv M M0 d D r τ B q p b 𝒥 s h polynomialMvPolynomial => ⟨fun N n P => (lv _ (Nat.mul_pos M0 n) (d.mul_right N)).elim fun _ L =>
      existsLog h polynomialMvPolynomial L, fun Γ Y k f L hf => by
  obtain ⟨𝒯, L₀⟩ := lv M M0 d
  obtain ⟨Γ₁, Y₁, L₁, u⟩ := coreConditionEqArithmeticAction up s h one_pos
  obtain ⟨R, -, hR⟩ := cardBound_12 (infLeLeftPosOfNeZero L L₁)
  obtain ⟨c, PP, c0, r1⟩ := red D
  choose 𝒞 f1 f2 using fun P => sg D P c c0
  choose S C s1 s2 using chartImpl h polynomialMvPolynomial L hf
  obtain ⟨C', hC⟩ := (((R.finite_toSet.preimage (f := ((↑) : D.subMembership 3 → _)) Subtype.val_injective.injOn).prod
    (PP.finite_toSet.biUnion fun P _ => f1 P)).image fun z => C (arithmeticActionImage auImpl (subgroupEquiv_2 z.1.2) z.2)).bddAbove
  obtain ⟨ε, e0, _, -, mvPolynomialInProof⟩ := derivativeInProof_5 L₀
  obtain ⟨C₀, c1, e⟩ := polynomialMvPolynomial.idealEqLog
  refine ⟨√(|C'| / (ε ^ (b * k) * C₀ ^ k)), fun y m => ?_⟩
  obtain ⟨γ, g1, P, g2, continuousLinearMapInProof⟩ := r1 y m
  obtain ⟨a, a1, t, t0, x, a2, a3⟩ := f2 P _ continuousLinearMapInProof
  obtain ⟨δ, d1, d2, d3⟩ := hR γ g1
  obtain ⟨ε', -, mulLePow⟩ := u _ d3.2
  have k1Impl := (s2 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a) (arithmeticAction δ (arithmeticAction γ y)) ⟨t, t0, arithmeticAction δ x, Set.mem_image_of_mem _ a2, (AutomorphicForms.Y.subringExtIdentity auImpl (subgroupEquiv_2 d2) a _).symm.subst
    (motive := fun Z => D.subringInProof_7 Z _ _) (AutomorphicForms.Y.subringExtSubring auImpl (subgroupEquiv_2 d2) a _ (a.existsValuationSubringAlgebraMap.2 a2) a3).2⟩).trans
    ((hC ⟨(⟨δ, d2⟩, a), ⟨d1, Set.mem_biUnion g2 a1⟩, rfl⟩).trans (le_abs_self _))
  have k2Impl := (mvPolynomialInProof _ (fMemAdjoin ε' (singleInProof_4 h m))).1 _ (s1 (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a))
  rw [← AutomorphicForms.P.arithmeticActionIdentity, FixedLocusForms.ModCastBetaReduceTheory.arithmeticActionIdentity_17 H.distBound_5 (L.1 d3.1) m ((arithmeticActionIff.1 hf).2 _ d3.1 _ m), mulLePow y m, H.powEqFinrank] at k1Impl
  rw [arithmeticActionEqNorm L₀ _ (singleInProof_4 h m)] at k2Impl
  generalize subgroupEquiv (SiegelModularVarieties.arithmeticActionImpl ε'.1 (τ y)) (S (arithmeticActionImage auImpl (subgroupEquiv_2 d2) a)) = w at k1Impl k2Impl
  haveI : Nonempty (SiegelModularVarieties.toLexInProof g M) := ⟨fun _ => ⟨0, M0⟩⟩
  have g0Impl := valuePos_19 m
  have n0 := (singleInProof_4 h m).2.det_pos
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (belowMax (spanBound M (τ y)) (𝒥 y) (2 * b)) k) (Real.sqrt_nonneg _))
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ (pow_pos g0Impl (p * k))
  calc _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * ε ^ (b * k) * C₀ ^ k := by ring
    _ ≤ ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * (isUnitIffEval M (τ y) * w) ^ (b * k) * C₀ ^ k := by gcongr
    _ = ‖f y‖ ^ 2 * cardEqT D y ^ (p * k) * w ^ (b * k) * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := by ring
    _ ≤ |C'| * (isUnitIffEval M (τ y) ^ (b * k) * C₀ ^ k) := mul_le_mul_of_nonneg_right k1Impl (by rw [isUnitIffEval]; positivity)
    _ = |C'| * ‖spanBound M (τ y)‖ ^ (4 * b * k) * (C₀ * ((τ y).map im).det ^ b) ^ k := by rw [isUnitIffEval]; ring
    _ = _ := by rw [← e y (aIdentity_5 m)]; ring⟩
end PureShimura.InvariantKernel.U
