module
public import P.IntegralSubmoduleSystems.IntegralModelReduction.RelGrpOver
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.Frobenius
public import P.IntegralSubmoduleSystems.IntegralModelReduction.ConstEqZero
public import P.IntegralSubmoduleSystems.IntegralModelReduction.PadicValIntBound
public import P.IntegralSubmoduleSystems.IntegralModelReduction.MulBound2
public import P.Framework.GaussianModels.StepRankIntegrals.GeometryPlace
public import P.Framework.ArakelovDegreeBounds.FiltrationHeights.BoundedDegree
public import P.Framework.GaussianModels.StepRankIntegrals.GrpOverStep
public import P.Framework.GaussianModels.StepRankIntegrals.StepGt
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
public import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SqrtBound
public import P.Framework.BinaryFormFiltrations.SaturatedFamilies.SatTendstoAtTopCiSup

namespace ArithmeticProofFramework.ZerosVariant
end ArithmeticProofFramework.ZerosVariant
open ArithmeticProofFramework.ZerosVariant

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace ZeroFreeHalfPlane.Field
open ArithmeticProofFramework RadialMetricAction BinaryForms

namespace PairCondition
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : FiniteMassSubmoduleSystem.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : PairCondition 𝔽 O M P 𝔓)

theorem integrableGtStep_8 (c : SaturatedFiltration M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.relGrpOver_3 (c.step a) s E := by
  have h := BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => B.relGrpOver_3 𝔟 s E) (B.constEqZero_2 s E)
    (B.constEqZero_3 s E)
  simpa using h

theorem toFLeAlgebraMap (c : SaturatedFiltration M) {s u : O} (hsuImpl : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : IsIntegerStepWithin z R) :
    c.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * (c.fiber (algebraMap O 𝔽 s, 1)).firstMoment -
        ∫ a, B.relGrpOver_3 (c.step a) s (2 * R) ≤
      B.surjectiveIffValuation.b (c.fiber (algebraMap O 𝔽 s, 1)) (B.surjectiveIffValuation.isUnitIffEval z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with hSpanIdentity
  have hp : p ≠ 0 := by simp [hSpanIdentity, Prod.ext_iff]
  have hFinitePlaceIdentity_6 : s - u ≠ 0 := sub_ne_zero.2 hsuImpl
  have hw1 : 1 ≤ B.val (s - u) := (B.algebraMapInProof_8 (s - u) hFinitePlaceIdentity_6 1).1 (by simpa using hP)
  set quantitativeInProof_4 : ℝ≥0 := (B.val (s - u) : ℝ≥0) with hqnImpl
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have hPosIffNeZeroIdentity : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((quantitativeInProof_4 : ℝ≥0) : ℝ) = w := by simp [hqnImpl, hw]
  have hm : totalRank (M.Sub Unit) = 1 := B.matrixIdentity_7
  set y := c.fiber p with hy
  have hstepImpl : ∀ a, y.step a = (c.step a).fiber p := fun a => IsL2Filtration.stepEqApp _ a
  have hRangeEqBy_5 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : SaturatedFamily M => 𝔟.fiber p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (hstepImpl a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.surjectiveIffValuation.isUnitIffEval (quantitativeInProof_4 • z) with hn0Impl
  have hIntegralIdentityIdentity_3 : B.surjectiveIffValuation.integralIdentity n0 = 0 := (B.surjectiveIffValuation.integralIdentityIdentity (quantitativeInProof_4 • z) 0).2.1
  have hg : (toF (matrixInProof_31 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [matrixInProof_31, Matrix.det_fin_two]
  set f : SaturatedFamily M → ℝ := fun 𝔟 =>
    𝔟.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * 𝔟.rank - B.relGrpOver_3 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).matrixLimUnder (toF (matrixInProof_31 u)) z R - if a < 0 then z.firstMoment else 0 :=
    BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 c (fun 𝔟 => 𝔟.matrixLimUnder (toF (matrixInProof_31 u)) z R)
      (by simp only [BinaryForms.AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.botEqZero, matrixEqZero_2])
      (by simp only [BinaryForms.AntiSumRangeSuccTheory.constEqMatrix hg hz, L2Filtration.topIdentity_3])
  have hI2 := L2Filtration.integrableGtStep_5 y
  have powIdentity_9 := B.integrableGtStep_8 c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).matrixLimUnder (toF (matrixInProof_31 u)) z R - if a < 0 then z.firstMoment else 0) -
        z.firstMoment * (RealValuedLattice.val (y.step a) - if a < 0 then totalRank (M.Sub Unit) else 0) -
          B.relGrpOver_3 (c.step a) s (2 * R) := by
    funext a
    rw [hstepImpl a, FiniteMassSubmoduleSystem.subCardEq, SaturatedFamily.tendstoNhdsUniqueEq _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have hJImpl : MeasureTheory.Integrable fun a =>
      ((c.step a).matrixLimUnder (toF (matrixInProof_31 u)) z R - if a < 0 then z.firstMoment else 0) -
        z.firstMoment * (RealValuedLattice.val (y.step a) - if a < 0 then totalRank (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have hStepIdentity_4 : ∫ a, f (c.step a) =
      c.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * y.firstMoment - ∫ a, B.relGrpOver_3 (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub hJImpl powIdentity_9,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← L2Filtration.stepIdentity_7]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact hJImpl.sub powIdentity_9
  have hgint : MeasureTheory.Integrable fun a => B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize ((c.step a).fiber p)) n0.pt.1 := by
    have h' := BinaryForms.AntiSumRangeSuccTheory.integrableGtStep_4 (r := 0) c (fun 𝔟 => B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize (𝔟.fiber p)) n0.pt.1)
      (by
        simp only [SaturatedFamily.constEqS]
        rw [B.surjectiveIffValuation.subEqBot]
        exact ClosedSubmoduleSystem.subEqZero_2 n0.pt.2)
      (by
        simp only [SaturatedFamily.constEqS]
        rw [B.surjectiveIffValuation.subIdentity_2, ClosedSubmoduleSystem.ClosedMatrixIdentityGrpOverCmpData.integralIdentityIdentity_10 n0.pt.2]
        exact hIntegralIdentityIdentity_3)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have hptImpl : ∀ a, w * f (c.step a) ≤ B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize ((c.step a).fiber p)) n0.pt.1 :=
    fun a => B.padicValIntBound_3 (c.deg a) hsuImpl hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize ((c.step a).fiber p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint hptImpl
  rw [MeasureTheory.integral_const_mul, hStepIdentity_4] at hmono
  have hby : B.surjectiveIffValuation.b y n0 = ∫ a, B.surjectiveIffValuation.T.limUnderAtTop_2 (B.surjectiveIffValuation.realize ((c.step a).fiber p)) n0.pt.1 := by
    rw [B.surjectiveIffValuation.grpOverIdentity_2 y hRangeEqBy_5 n0 hIntegralIdentityIdentity_3]
    simp_rw [hstepImpl]
  rw [← hby] at hmono
  have hHpure : ∀ n, B.surjectiveIffValuation.b y n = B.surjectiveIffValuation.b y.shiftByNegFirstMoment n := fun n => by
    have h' := B.surjectiveIffValuation.natAbsEqMul 1 (-y.firstMoment) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have hnuImpl : ∀ (x : M.F) (t : ℝ≥0), B.surjectiveIffValuation.isUnitIffEval (t • x) = B.surjectiveIffValuation.isUnitIffEval (t • x.shiftByNegFirstMoment) := by
    intro x t
    show B.surjectiveIffValuation.realizeFiltration (t • x).shiftByNegFirstMoment = B.surjectiveIffValuation.realizeFiltration (t • x.shiftByNegFirstMoment).shiftByNegFirstMoment
    rw [L2Filtration.eqOrNeFieldSimpEq, L2Filtration.eqOrNeFieldSimpEq, L2Filtration.midEq hm]
  have hy0 : y.shiftByNegFirstMoment.firstMoment = 0 := L2Filtration.valueEqZero_13 hm y
  have hx0 : (quantitativeInProof_4 • z.shiftByNegFirstMoment).firstMoment = 0 := by rw [L2Filtration.mulIdentity_2, L2Filtration.valueEqZero_13 hm, mul_zero]
  have hq1Impl : (1 : ℝ≥0) ≤ quantitativeInProof_4 := by rw [hqnImpl]; exact_mod_cast hw1
  have hInvLtOneOfOneLtIdentity : quantitativeInProof_4⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1Impl
  have hscImpl := mulBoundInProof_49 B.surjectiveIffValuation hy0 hx0 hInvLtOneOfOneLtIdentity
  have hq0Impl : quantitativeInProof_4 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos hq1Impl)
  have hqqImpl : quantitativeInProof_4⁻¹ • quantitativeInProof_4 • z.shiftByNegFirstMoment = z.shiftByNegFirstMoment := by rw [smul_smul, inv_mul_cancel₀ hq0Impl, one_smul]
  rw [hqqImpl] at hscImpl
  have e1 : B.surjectiveIffValuation.b y n0 = B.surjectiveIffValuation.b y.shiftByNegFirstMoment (B.surjectiveIffValuation.isUnitIffEval (quantitativeInProof_4 • z.shiftByNegFirstMoment)) := by
    rw [hHpure, hn0Impl, hnuImpl]
  have e2 : B.surjectiveIffValuation.b y (B.surjectiveIffValuation.isUnitIffEval z) = B.surjectiveIffValuation.b y.shiftByNegFirstMoment (B.surjectiveIffValuation.isUnitIffEval z.shiftByNegFirstMoment) := by
    rw [hHpure]
    have h' := hnuImpl z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have hNNRealIdentity_8 : ((quantitativeInProof_4⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [hNNRealIdentity_8, ← e1] at hscImpl
  calc _ = 1 / w * (w * (c.matrixLimUnder (toF (matrixInProof_31 u)) z R - z.firstMoment * y.firstMoment -
          ∫ a, B.relGrpOver_3 (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.surjectiveIffValuation.b y n0 := by gcongr
    _ ≤ _ := hscImpl

end PairCondition
end ZeroFreeHalfPlane.Field
