import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePrimesCondition
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem aMemIntermediateField {L : Type} [CompleteRankLattice L] (v : GeometryPlace L) (x0 x1 z : L2Filtration L) (m : ℝ≥0) (X c : ℝ)
    (hClosedBallMembership : radius x0.shiftByNegFirstMoment = X) (hX1 : radius x1.shiftByNegFirstMoment = X) (hz : dist z x0 ≤ 2)
    (hb : (m : ℝ) * (X ^ 2 - 2 * X) - c ≤ v.b x1 (v.isUnitIffEval (m • z))) :
    dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • x1)) ≤ 2 * m + √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
  have xNeZeroIsHomogeneousXNotMem : 0 ≤ X := hClosedBallMembership ▸ valueNonneg _
  have m0 : (0 : ℝ) ≤ m := m.2
  have isOpenMemTarget : dist (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) ≤ 2 * m := by
    refine (v.integralIdentityIdentity _ _).1.trans ?_
    rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.distIdentity]
    have h : dist x0.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ 2 := (L2Filtration.distBound_2 v.totalRank_eq_one x0 z).trans
        ((dist_comm x0 z).le.trans hz)
    nlinarith
  have e0 : dist (v.isUnitIffEval (m • x0)) L2Point.o = m * X := by
    rw [v.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, hClosedBallMembership]
  have ho : dist (v.isUnitIffEval (m • z)) L2Point.o ≤ m * (X + 2) := by
    linarith [dist_triangle (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0)) L2Point.o,
        dist_comm (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x0))]
  have hvol := (v.integralIdentityIdentity (m • z) (m • z)).2.1
  have limUnderAtTop := (v.matrixEqDist (m • x1) (m • z)).2 _ hvol
  have bs : v.b (m • x1) (v.isUnitIffEval (m • z)) = m * v.b x1 (v.isUnitIffEval (m • z)) := by
    have h := v.natAbsEqMul m 0 x1 (v.isUnitIffEval (m • z))
    rwa [L2Filtration.natAbsEqX] at h
  rw [bs, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, hX1] at limUnderAtTop
  have d0 := dist_nonneg (x := v.isUnitIffEval (m • z)) (y := L2Point.o)
  have sq : dist (v.isUnitIffEval (m • z)) L2Point.o ^ 2 ≤ (m * (X + 2)) ^ 2 := pow_le_pow_left₀ d0 ho 2
  have key : dist (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1)) ≤ √(m ^ 2 * (8 * X + 4) + 2 * m * c) := by
    refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
    nlinarith [mul_le_mul_of_nonneg_left hb m0]
  linarith [dist_triangle (v.isUnitIffEval (m • x0)) (v.isUnitIffEval (m • z)) (v.isUnitIffEval (m • x1))]

theorem kposIsCoprimeZeroLeft (onePointInfty_2 : SubmoduleCondition_14) (onePointData : SubmoduleSupportMonomialCondition) (submoduleCondition_69 : SubmoduleCondition_18) : SubmodulePrimesCondition := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S hy hk hN
  have kpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have valuationBound_17 : F.SubringLamCondition (0, 1) := ⟨isCoprime_zero_left.2 isUnit_one, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hAlgebraicClosureIdentity_2 := onePointInfty_2 F (0, 1) valuationBound_17
  obtain ⟨τ₀, nonneg, sum, law⟩ := S.hA.stepBoundInProof_2 F.E (by simpa [atTopElim] using hAlgebraicClosureIdentity_2)
  have hCardLeR : F.E.sumR = k * ρ := by simp [BinaryForms.Data.sumR, F.range]
  refine ⟨τ₀, nonneg, fun t => (sum t).trans (le_of_eq ?_), fun ℓ u hu => ?_⟩
  · have hD : ∀ v, d.D (F.E.z v) = d.D y := fun v => by rw [F.lab]; exact d.actNatAbsEq _ hy
    simp only [hD, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hCardLeR, F.diteEqLeftConstEq,
        BaseRedAlgebraMapOnFunData.supportLeUniv]
    push_cast
    ring
  dsimp only
  have hIsCoprimeOneRightIdentity : F.SubringLamCondition ((u : ℤ), 1) := ⟨isCoprime_one_right, one_ne_zero, fun v h => by
    have := hN v; rw [mul_one] at h; omega⟩
  have hKposInProof := onePointInfty_2 F ((u : ℤ), 1) hIsCoprimeOneRightIdentity
  obtain ⟨powMemSubmodule_2, isIntegralInProof_15, -, -⟩ := onePointData F S (0, 1) hy valuationBound_17
  obtain ⟨z, subringInProof_8, -, totalDegreeEqElim, isIntegralInProof⟩ := TransIsBigOCeilLtAddOneTheory.existsAlgebraMapRange d powMemSubmodule_2 ((k : ℝ≥0)⁻¹)
  have hSupportMonomialEqBy : BinaryForms.IsIntegerStepWithin z (ρ + 1) := by
    have h := isIntegralInProof _ isIntegralInProof_15
    have e : ((((k : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * ((k * ρ : ℕ) : ℝ)) = ρ := by
      push_cast; field_simp
    rwa [e, Nat.ceil_natCast] at h
  have G := law (u : ℤ) ℓ z (ρ + 1) (by exact_mod_cast hu.ne') (by simpa [atTopElim] using hKposInProof) subringInProof_8 hSupportMonomialEqBy
  have addBound_2 := BinaryForms.addBound_2 A.mass F.E.toData hk 1 (by simp) (by simpa [atTopElim] using hAlgebraicClosureIdentity_2) k (by simp)
      (by positivity) z (ρ + 1) hSupportMonomialEqBy
  simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
      neg_zero,
    NNReal.coe_natCast] at addBound_2
  have short := L2Filtration.distBound_2 (A.pl ℓ).totalRank_eq_one z ((k : ℝ≥0)⁻¹ • F.E.ringHomBound (0, 1))
  rw [L2Filtration.eqOrNeFieldSimpEq] at short
  have e0 : F.ringHomBound (0, 1) = F.E.ringHomBound (0, 1) := by
    simp only [BaseRedAlgebraMapOnFunData.ringHomBound, atTopElim, Int.cast_zero, Int.cast_one]
  have e1 : F.ringHomBound ((u : ℤ), 1) = F.E.ringHomBound (((u : ℤ) : ℚ), 1) := by
    simp only [BaseRedAlgebraMapOnFunData.ringHomBound, atTopElim, Int.cast_one]
  have hDistIdentity_12 : dist z ((k : ℝ≥0)⁻¹ • F.E.ringHomBound (0, 1)) ≤ 2 := by rw [← e0]; exact totalDegreeEqElim
  have ContainsSpecialLinearPtsCondition : 0 ≤ radius (F.E.ringHomBound (0, 1)).shiftByNegFirstMoment := valueNonneg _
  have hQ : radius (F.E.ringHomBound (0, 1)).shiftByNegFirstMoment ^ 2 / k - 2 * radius (F.E.ringHomBound (0, 1)).shiftByNegFirstMoment ≤
      (F.E.h A.mass).matrixLimUnder 1 z (ρ + 1) - z.firstMoment * ∑ v, (F.E.z v).firstMoment := by
    nlinarith [addBound_2, mul_le_mul_of_nonneg_right (short.trans hDistIdentity_12) ContainsSpecialLinearPtsCondition]
  rw [Nat.cast_add, Nat.cast_one] at G
  set m : ℝ≥0 := ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ≥0) with hm
  have mm : (m : ℝ) = ((padicValInt (ℓ : ℕ) ((u : ℕ) : ℤ) : ℕ) : ℝ) := by
    rw [hm, NNReal.coe_natCast]
  have hb : (m : ℝ) * ((radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / k) ^ 2 - 2 * (radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / k)) -
      2 * ((ρ : ℝ) + 1) * τ₀ ℓ / k ≤ (A.pl ℓ).b ((k : ℝ≥0)⁻¹ • F.ringHomBound ((u : ℤ), 1))
          ((A.pl ℓ).isUnitIffEval (m • z)) := by
    have h := (A.pl ℓ).natAbsEqMul (k : ℝ≥0)⁻¹ 0 (F.ringHomBound ((u : ℤ), 1)) ((A.pl ℓ).isUnitIffEval (m • z))
    rw [L2Filtration.natAbsEqX, NNReal.coe_inv, NNReal.coe_natCast] at h
    rw [h, e0, e1]
    have hm1 := mul_le_mul_of_nonneg_left hQ m.2
    rw [← mm] at G
    have hG : (m : ℝ) * (radius (F.E.ringHomBound (0, 1)).shiftByNegFirstMoment ^ 2 / k - 2 * radius (F.E.ringHomBound (0, 1)).shiftByNegFirstMoment) - 2 *
        ((ρ : ℝ) + 1) * τ₀ ℓ ≤
        (A.pl ℓ).b (F.E.ringHomBound (((u : ℤ) : ℚ), 1)) ((A.pl ℓ).isUnitIffEval (m • z)) :=
      (sub_le_sub_right hm1 (2 * ((ρ : ℝ) + 1) * τ₀ ℓ)).trans G
    have := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 kpos.le)
    refine le_trans (le_of_eq ?_) this
    field_simp
  have hClosedBallMembership : radius ((k : ℝ≥0)⁻¹ • F.ringHomBound (0, 1)).shiftByNegFirstMoment = radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, inv_mul_eq_div]
  have hX1 : radius ((k : ℝ≥0)⁻¹ • F.ringHomBound ((u : ℤ), 1)).shiftByNegFirstMoment = radius (F.ringHomBound (0, 1)).shiftByNegFirstMoment / k := by
    rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, submoduleCondition_69 F _ _ hIsCoprimeOneRightIdentity valuationBound_17, NNReal.coe_inv, NNReal.coe_natCast,
        inv_mul_eq_div]
  refine (aMemIntermediateField (A.pl ℓ) _ _ z m _ _ hClosedBallMembership hX1 totalDegreeEqElim hb).trans (le_of_eq ?_)
  congr 2
  ring

theorem arithmeticFilter_7 : SubmoduleConditionCondition_4 := fun _ _ _ onePointInfty_2 onePointData submoduleCondition_69 => kposIsCoprimeZeroLeft onePointInfty_2 onePointData submoduleCondition_69

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.SubmodulePrimesCondition
