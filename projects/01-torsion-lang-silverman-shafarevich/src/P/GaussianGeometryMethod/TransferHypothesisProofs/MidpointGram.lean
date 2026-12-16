import P.GaussianGeometryMethod.DependencyLiftSteps.BirationalData
import P.GaussianGeometryMethod.DependencyLiftSteps.MulBound
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace ExplicitInequalitiesCondition
variable {A : SubmoduleMaskElimMaskData} {q : Nat.Primes}
theorem mulBoundInProof_265 (midpoint : PlaceMatrixCondition) {c : ℝ} (mapDomainEqDegree : PrimesSubgroupEquivPolynomialData A c) {U T : A.M.F} {h : subgroupEquiv} {R N : ℕ} {μ : ℝ≥0}
    {B θ η ε : ℝ} (fin : A.RangeStepCondition U) (lab : BinaryForms.IsIntegerStepWithin U R) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hN : (N : ℝ) * θ ^ 4 = 1)
    (hB : μ * radius U.shiftByNegFirstMoment ≤ B) (hη : μ * η ≤ B ^ 2 * θ ^ 4 / 2) (c₁ : A.B.scalarColumnImage q ((N : ℝ≥0) • U) (h • U) ≤ η)
    (c₂ : A.B.scalarColumnImage q ((N : ℝ≥0) • h • U) U ≤ η) (hT : dist T (h • T) ≤ ε) :
    (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • U)) - ε * B - 2 * θ * B * radius T.shiftByNegFirstMoment ≤
      (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ * μ) • (U ⊞₂ h • U))) := by
  have inlInr_2 : 0 < N := Nat.pos_of_ne_zero fun e => by simp [e] at hN
  have s0 : 0 ≤ μ * radius U.shiftByNegFirstMoment := mul_nonneg μ.2 (valueNonneg _)
  have constantZeroImpl : 0 ≤ B := s0.trans hB
  have existsMatrixFull : ∀ y z : A.M.F, (A.natDegreeNeEval_2 q).isUnitIffEval (h • y) = h • (A.natDegreeNeEval_2 q).isUnitIffEval y ∧
      (A.natDegreeNeEval_2 q).b (h • z) (h • (A.natDegreeNeEval_2 q).isUnitIffEval y) = (A.natDegreeNeEval_2 q).b z ((A.natDegreeNeEval_2 q).isUnitIffEval y) := fun y z => A.placeEq q h y z _
  have norm : radius (h • U).shiftByNegFirstMoment = radius U.shiftByNegFirstMoment := by
    rw [← (A.natDegreeNeEval_2 q).distIdentity_5, ← (A.natDegreeNeEval_2 q).distIdentity_5, (existsMatrixFull U U).1, ← _root_.dist_smul h ((A.natDegreeNeEval_2 q).isUnitIffEval U),
      (A.integralIdentityIdentity_3 q h L2Point.o).2]
  have cross : ∀ w Θ : A.M.F, A.RangeStepCondition w → A.RangeStepCondition Θ → BinaryForms.IsIntegerStepWithin w R → BinaryForms.IsIntegerStepWithin Θ R → radius Θ.shiftByNegFirstMoment = radius U.shiftByNegFirstMoment →
      A.B.scalarColumnImage q ((N : ℝ≥0) • w) Θ ≤ η → A.B.matrixSupportMonomial q (μ • Θ) (μ • w) ≤ B ^ 2 * θ ^ 4 := fun w Θ f f' l l' e hc => by
    refine (mapDomainEqDegree.cross q w Θ R N μ f f' l l' inlInr_2).trans ?_
    have inv : (2 * N : ℝ)⁻¹ = θ ^ 4 / 2 := inv_eq_of_mul_eq_one_right (by linarith)
    have h₁ := mul_le_mul_of_nonneg_left hc μ.coe_nonneg
    have h₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s0 hB 2) (pow_pos hθ 4).le
    rw [e, div_eq_mul_inv, inv]
    linarith
  have main := midpoint (A.natDegreeNeEval_2 q) (μ • U) (μ • h • U) T _
    (cross U (h • U) fin (fin.valuationStrictBound h) lab (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lab h) norm c₁)
    (cross (h • U) U (fin.valuationStrictBound h) fin (TransIsBigOCeilLtAddOneTheory.mapTopMapBot lab h) lab rfl c₂)
  have err : √(2 * (B ^ 2 * θ ^ 4) + radius (μ • U).shiftByNegFirstMoment * √(B ^ 2 * θ ^ 4)) ≤ 2 * θ * B := by
    rw [show B ^ 2 * θ ^ 4 = (B * θ ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3]
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h₁ := mul_le_mul_of_nonneg_right hB (show 0 ≤ B * θ ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ.le hθ₁ (n := 2)) (show 0 ≤ (θ * B) ^ 2 by positivity)
    nlinarith [sq_nonneg (θ * B)]
  have swap : (μ • h • U : A.M.F) = h • μ • U := (A.toMassActSubmoduleSystemChainData.subgroupEquivNatAbsEq h μ U).symm
  have evalBoundInProof := (abs_le.1 (((A.natDegreeNeEval_2 q).integralIdentityIdentity T (h • T)).2.2.2.2 ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • h • U)) L2Point.o
    ((A.natDegreeNeEval_2 q).integralIdentityIdentity _ T).2.1 (A.natDegreeNeEval_2 q).integralIdentityEqZero)).1
  rw [(A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).valueEqZero_16, (A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3, norm] at evalBoundInProof
  have statement_eq_proof_type : (A.natDegreeNeEval_2 q).b (h • T) ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • h • U)) = (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval (μ • U)) := by
    rw [swap, (existsMatrixFull (μ • U) T).1, (existsMatrixFull (μ • U) T).2]
  have prod := mul_le_mul ((L2Filtration.distBound_2 (L := A.M.Sub Unit) A.eNNRealLeMetric T (h • T)).trans hT) hB s0 (dist_nonneg.trans hT)
  have e0 := mul_nonneg (dist_nonneg.trans hT) constantZeroImpl
  have := mul_le_mul_of_nonneg_left err (valueNonneg T.shiftByNegFirstMoment)
  rw [mul_smul, boxIdentity μ]
  linarith
end ExplicitInequalitiesCondition

theorem midpointGram : DepConditionCondition_28 := by
  intro midpoint gram A n ι _ _ K dep τ hN hS R q m hG T ε ε0 hT
  obtain ⟨u₀, succ, isRelPrimeBind⟩ := R.existsMatrixDiagonal
  have all := (gram K dep τ hN hS).all
  have g0Impl : 0 ≤ valuationLtOne K.S (aevalEqCoeff K dep τ) 0 := Real.sqrt_nonneg _
  generalize valuationLtOne K.S (aevalEqCoeff K dep τ) 0 = g at isRelPrimeBind all g0Impl
  have LatticeSubmoduleCondition := hN.starPos
  have valueNeZero_21 := hN.lamStrictBound
  have hValuePosIdentity_7 := hN.valuePos_4 60
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hG.pos
  have hg : g ≤ (K.Q : ℝ) ^ 21 * K.lam / 2 := by
    refine le_of_mul_le_mul_left (all.trans_eq ?_) hN.valuePos_8
    rw [← hN.powIdentity_14]
    ring
  have torsionPoints_2 : 100 * K.erImpl 60 ≤ K.lam := (hN.mulBoundInProof_6 (by norm_num)).trans_eq RealDepData.LamLowDepData.lamIdentity_3
  have hLamEqLeMulOfOneLeLeft : K.lam ≤ (K.Q : ℝ) ^ 21 * K.lam := le_mul_of_one_le_left valueNeZero_21.le (hN.oneLeLam 21)
  have root : ∀ l : ℕ, (1 : ℝ) ≤ √2 ^ l ∧ √2 ^ l * √2 ^ l = 2 ^ l := fun l =>
    ⟨one_le_pow₀ (Real.one_le_sqrt.2 one_le_two), by rw [← mul_pow, Real.mul_self_sqrt zero_le_two]⟩
  have size : ∀ l ≤ K.j₀, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).shiftByNegFirstMoment ≤ m * (g / √2 ^ l + 2 * K.erImpl 60) := fun l hl => by
    have s0 := one_pos.trans_le (root l).1
    refine (mul_le_mul_of_nonneg_left (isRelPrimeBind l hl).2 (NNReal.coe_nonneg _)).trans_eq ?_
    push_cast
    rw [inv_pow, ← (root l).2]
    field_simp
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = m * ((K.Q : ℝ) ^ 21 * K.lam) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (K.Q : ℝ) ^ 25 := ⟨_, rfl⟩
  have valueNeZero_6 : 0 < θ := hθ ▸ by positivity
  have eta : ∀ l : ℕ, ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * K.S.η ≤ B ^ 2 * θ ^ 4 / 2 := fun l => by
    have h₁ : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) ≤ m := by
      push_cast
      exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h₂ : B ^ 2 * θ ^ 4 = (m * K.erImpl 29) ^ 2 := by
      rw [hB, hθ, RealDepData.LamLowDepData.lamIdentity_4]
      field_simp
    have h₃ : 100 ≤ K.erImpl 29 := le_trans (by linarith [hN.oneBound_7 (i := 30) (by norm_num)])
      (hN.mulBoundInProof_6 (i := 29) (j := 30) (by norm_num))
    have h₄ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans m1)) 2
    have h₅ := mul_le_mul h₁ hN.levelLeOne K.S.hValuePos_2.le (zero_le_one.trans m1)
    rw [h₂]
    nlinarith
  have steps : ∀ l ≤ K.j₀, (A.natDegreeNeEval_2 q).b T (R.mvPolynomialEqAeval q m) - l * (ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment) ≤
      (A.natDegreeNeEval_2 q).b T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ ^ l * m : ℝ≥0) • R.U l)) := fun l hl => by
    induction l with
    | zero => simp [u₀, DepSubmoduleSubgroupEquivDepData.mvPolynomialEqAeval]
    | succ l ih =>
      have lt : l < K.j₀ := hl
      have bound : ((2⁻¹ ^ l * m : ℝ≥0) : ℝ) * radius (R.U l).shiftByNegFirstMoment ≤ B := by
        refine (size l lt.le).trans (hB ▸ mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans m1))
        linarith [div_le_self g0Impl (root l).1]
      have step := ExplicitInequalitiesCondition.mulBoundInProof_265 midpoint K.S.bGt.twist (isRelPrimeBind l lt.le).1.1 (isRelPrimeBind l lt.le).1.2.1 valueNeZero_6
        (hθ ▸ (div_le_one (hN.powStrictBound_2 25)).2 (hN.oneLeLam 25)) (N := K.Q ^ 100)
        (by rw [hθ]; push_cast; field_simp) bound (eta l) (hG.merge l lt).1 (hG.merge l lt).2 (hT l lt)
      rw [succ, pow_succ', mul_assoc (2⁻¹ : ℝ≥0), Nat.cast_succ]
      linarith [ih lt.le]
  have last := (abs_le.1 ((A.natDegreeNeEval_2 q).distBound_13 T ((A.natDegreeNeEval_2 q).isUnitIffEval ((2⁻¹ ^ K.j₀ * m : ℝ≥0) • R.U K.j₀)))).2
  rw [(A.natDegreeNeEval_2 q).distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, valuationIdentity_3] at last
  have deep : (K.Q : ℝ) ^ 21 ≤ √2 ^ K.j₀ := by
    refine (mul_self_le_mul_self_iff (by positivity) (by positivity)).2 ?_
    rw [(root _).2, ← pow_add]
    exact_mod_cast hN.depth.1
  have small : g / √2 ^ K.j₀ + 2 * K.erImpl 60 ≤ K.lam := by
    have : g / √2 ^ K.j₀ ≤ K.lam / 2 := by
      rw [div_le_iff₀ (one_pos.trans_le (root _).1)]
      nlinarith
    linarith
  have powerSeries := valueNonneg T.shiftByNegFirstMoment
  have j0Impl : (K.j₀ : ℝ) ≤ (K.Q : ℝ) ^ 2 := by exact_mod_cast hN.depth.2.2
  have constantZeroImpl : 0 ≤ B := hB ▸ by positivity
  have tot : (A.natDegreeNeEval_2 q).b T (R.mvPolynomialEqAeval q m) ≤ m * ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
    have h₁ := mul_le_mul_of_nonneg_left ((size _ le_rfl).trans (mul_le_mul_of_nonneg_left small (zero_le_one.trans m1))) powerSeries
    have h₂ := mul_le_mul_of_nonneg_right j0Impl (show 0 ≤ ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment by positivity)
    have h₃ : (K.Q : ℝ) ^ 2 * (ε * B + 2 * θ * B * radius T.shiftByNegFirstMoment) =
        m * (2 * K.erImpl 2 * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
      rw [hB, hθ, RealDepData.LamLowDepData.lamIdentity_4]
      field_simp
      ring
    linarith [steps _ le_rfl]
  have matrixIdentity_5 : m * Real.log (q : ℕ) ≤ K.L := by linarith [hG.hi, hN.logDetEqMax.1]
  have hValuePosIdentity_6 := hN.valuePos_4 2
  have fst : K.L * (K.lam + 2 * K.erImpl 2) ≤ K.erImpl 11 * K.J := by
    have h₁ : K.L * K.lam = K.erImpl 13 * K.J := by rw [← RealDepData.LamLowDepData.lamIdentity_3, RealDepData.LamLowDepData.mulEqAdd_2]
    have h₂ : K.L * K.erImpl 2 = K.erImpl 15 * K.J := RealDepData.LamLowDepData.mulEqAdd_2 2
    have h₃ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 11) (j := 13) (by norm_num)) hN.valuePos_3.le
    have h₄ := mul_le_mul_of_nonneg_right (hN.mulBoundInProof_6 (i := 11) (j := 15) (by norm_num)) hN.valuePos_3.le
    have h₅ := mul_pos (hN.valuePos_4 11) hN.valuePos_3
    linarith
  calc _ ≤ Real.log (q : ℕ) * (m * ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε)) :=
        mul_le_mul_of_nonneg_left tot (Real.log_natCast_nonneg _)
    _ ≤ K.L * ((K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 23 * K.lam * ε) := by
        rw [← mul_assoc, mul_comm _ (m : ℝ)]
        exact mul_le_mul_of_nonneg_right matrixIdentity_5 (by positivity)
    _ = K.L * (K.lam + 2 * K.erImpl 2) * radius T.shiftByNegFirstMoment + (K.Q : ℝ) ^ 10 * K.lam * K.J * ε := by
        rw [← hN.powIdentity_14]
        ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right fst powerSeries) le_rfl

end Arithmetic.AllDegreesForm.GaussianGeometryMethod.BoundedDegreeImpl
