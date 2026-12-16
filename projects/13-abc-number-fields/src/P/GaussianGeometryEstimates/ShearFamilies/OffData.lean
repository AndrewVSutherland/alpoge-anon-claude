import P.GaussianGeometryEstimates.ShearFamilies.ArithmeticCondition2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.RBound
import P.Framework.ArakelovDegreeBounds.FiltrationHeights.LogDegCondition

open scoped NNReal BigOperators

namespace Arithmetic.E.PminBigOperatorsTheory.filterInProof.CoeSumSumFilterTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic.E Arithmetic.E.InlCondition Arithmetic.E.PminBigOperatorsTheory

theorem inrLeMul (n : ℕ) (a : Fin n → ℝ≥0) :
    ∑ l ∈ Finset.range n, subMembership a l = ∑ j, a j * ((j : ℕ) + 1) := by
  unfold Ultralimits.subMembership
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  have hj := j.isLt
  have e : (Finset.range n).filter (fun l => l ≤ (j : ℕ)) = Finset.range ((j : ℕ) + 1) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [e, Finset.card_range]
  push_cast
  ring

theorem matrixEqRange (n : ℕ) (κ : ℝ) (a : Fin n → ℝ≥0) :
    eNNRealLeMetric n κ a = κ * ∑ l ∈ Finset.range n, (subMembership a l : ℝ) := by
  have h := congrArg (fun x : ℝ≥0 => (x : ℝ)) (inrLeMul n a)
  simp only [NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_natCast,
      NNReal.coe_one] at h
  rw [h, Ultralimits.eNNRealLeMetric, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mulSubSumSubDistrib : ArithmeticCondition_65 := by
  intro n κ a a' hκ ilImpl
  simp only [matrixEqRange]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  have h0 : ∀ l ∈ Finset.range n, (0 : ℝ) ≤ (subMembership a l : ℝ) - subMembership a' l := fun l _ =>
    sub_nonneg.2 (NNReal.coe_le_coe.2 (ilImpl l).1)
  have h1 : ∀ l ∈ Finset.range n, (subMembership a l : ℝ) - subMembership a' l ≤ 1 := fun l _ => by
    have := NNReal.coe_le_coe.2 (ilImpl l).2.1
    push_cast at this
    linarith
  refine ⟨mul_nonneg hκ (Finset.sum_nonneg h0), ?_⟩
  have hs : ∑ l ∈ Finset.range n, ((subMembership a l : ℝ) - subMembership a' l) ≤ n := by
    calc _ ≤ ∑ l ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum h1
      _ = n := by simp
  have := mul_le_mul_of_nonneg_left hs hκ
  linarith

theorem offData (hoff : SubmoduleCondition_14) : SubmoduleSupportMonomialCondition := by
  intro A σ _ _ Z α γ y ρ k H N π' F d n S s hy hs
  have off : F.E.subalgebraMvPolynomial (atTopElim s) := hoff F s hs
  have dEqAdd : F.E.sumR = k * ρ := by
    simp only [BinaryForms.Data.sumR, F.range, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul]
  refine ⟨ArithmeticGaussianGeometry.imageSubset F.E.toData F.E.fin (atTopElim s), ?_, ?_, ?_⟩
  · have h := IsCoprimePadicValIntTheory.onePointInfty F.E off
    rw [dEqAdd] at h
    exact h
  · show (F.E.ringHomBound (atTopElim s)).firstMoment = k * y.firstMoment
    rw [IsCoprimePadicValIntTheory.sumIdentity_3 F.E off]
    have e : ∀ v, (F.E.z v).firstMoment = y.firstMoment := fun v => by
      rw [F.lab v]
      exact GaussianGeometry.subgroupEquivMatrixEq A.toGaussianGeometry (F.g v) y
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  · have h := S.hA.clsInProof F.E s hs.1 off
    have e : ∀ v, d.D (F.E.z v) = d.D y := fun v => by
      rw [F.lab v]
      exact d.actNatAbsEq (F.g v) hy
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, dEqAdd,
        F.diteEqLeftConstEq] at h
    show d.D (F.E.ringHomBound (atTopElim s)) ≤ _
    unfold BaseRedAlgebraMapOnFunData.supportLeUniv
    push_cast at h ⊢
    linarith

end Arithmetic.E.PminBigOperatorsTheory.filterInProof.CoeSumSumFilterTheory
