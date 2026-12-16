import P.GaussianGeometryMethod.AllDegreesFormSteps.ArithmeticAllDegreesFormCondition
import P.GaussianGeometryMethod.AllDegreesFormSteps.Shift2
import P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LogBound
import P.GaussianGeometryEstimates.Ultralimits.ExistsIdealMvPolynomial

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0

namespace ElimLogCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {L : LiftData A n}
structure FieldIdentitySubmatrixCondition (L : LiftData A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.ratFuncSubmodule ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  arithmeticOrder : 2 * L.N * Real.exp (n * L.S.memOfValuationLeOne - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * logInProof_7 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + logInProof_6 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  lamBinEntropy_2 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  placeForm : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  mvPolynomialInProof_4 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end ElimLogCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AllDegreesForm.GaussianGeometryMethod
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction IsCompleteCAT0
open Arithmetic.E (submoduleInProof_16 LocMeasureCondition subalgebraMvPolynomial submoduleInProof_21 ZModCondition)
open Arithmetic.E.RuleSystemTransfer (eNNRealIdentity)

namespace ElimLogCondition
variable {A : SubmoduleMaskElimMaskData} {n : ℕ} {S : SubReadSurjReadData A n} {P : A.PrImpl} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.idealMvPowerSeries} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.idealMvPowerSeries} {E : FilterPrimesPrimesCondition A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.finrankBound P).M.F} {x : (A.finrankBound P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (valuationIdentity_2 : IsUniformLocal fun ω α => E α ω) (frame : MatrixCondition_2 P (finsuppEqAdd w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : WittVectorSubfieldCarrier P.1)))
  (hd : ∀ v, dist (y v) (S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (ncardCard v • y v) ≤ 2)
  (hx : dist x (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) ≤ 1)
include hP valuationIdentity_2 frame inj unit hd hu hx

theorem distLeAdd_20 : dist x ((∑ v : Fin (K + 2), ncardCard v) • S.mvPolynomialEqAeval (finsuppEqAdd w s)
    (arithmeticAllDegreesForm_4 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N ncardCard (P.2 s) valuationIdentity_2 frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold ncardCard; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrixIdentity_285] at exact
  have evalBoundInProof := (distBound_22 (A.finrankBound P).mass P.1 (N := fun v => onePointAlgebraicClosure (N v : ZMod P.1))
      (PrimesMassTheory.injectiveGtZMod.comp inj) u
    (fun v => ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) (onePointSubfield_2 (P.2 s))).1
  have sum : ∑ v, dist (u v) (ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (ncardCard v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have triImpl := dist_triangle (u v) (ncardCard v • y v)
          (ncardCard v • S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)
      rw [RadialMetricAction.distIdentity] at triImpl
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (ncardCard v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, minEqQ]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (evalBoundInProof.trans sum)) exact).trans_eq
      (by ring))

theorem powLeMul_13 (mulMemOfReal : MetricSpaceDistCondition) {r ρ : ℝ} (tendstoGtAtTop : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, radius (y v) = ρ)
    (hr : ∀ t, radius (S.mvPolynomialEqAeval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E) = r ∧
        (S.mvPolynomialEqAeval (finsuppEqAdd w t) (arithmeticAllDegreesForm_4 j) P E).firstMoment = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ radius x.shiftByNegFirstMoment * r := by
  have hm : ArithmeticProofFramework.totalRank ((A.finrankBound P).M.Sub Unit) = 1 := (A.finrankBound P).mass
  have aevalEqAlgebraMap := (S.cont P hP).aevalEqAlgebraMap E _ (arithmeticAllDegreesForm_4 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) valuationIdentity_2 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => lamBound_6 j) inj unit
  simp only [← map_intCast P.2, ← matrixIdentity_285, subEqCard_3, Finset.univ_unique,
      Finset.sum_singleton] at aevalEqAlgebraMap
  have hDistBound_18 : ∑ v, r * (r - dist (u v) (S.mvPolynomialEqAeval (finsuppEqAdd w (N v)) (arithmeticAllDegreesForm_4 j) P E)) - S.κ ≤
      conePairing (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s)))
               (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E) :=
    (hr 0).1 ▸ aevalEqAlgebraMap
  have onePointInfinite := powLeDist_5 mulMemOfReal tendstoGtAtTop he (fun v => (hr (N v)).1) hy hd hu
  have isOpenMemTarget := matrixLeDist (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E)
    (evalIdentity_7 P.1 (fun v => onePointAlgebraicClosure (N v : ZMod P.1)) u (onePointSubfield_2 (P.2 s))) x
  have cs := (abs_le.1 (matrixLeMul x.shiftByNegFirstMoment (S.mvPolynomialEqAeval (finsuppEqAdd w s) (arithmeticAllDegreesForm_4 j) P E).shiftByNegFirstMoment)).2
  have c₂ := mul_le_mul_of_nonneg_left ((L2Filtration.rBound_2 hm _).trans_eq (hr s).1) (valueNonneg x.shiftByNegFirstMoment)
  rw [L2Filtration.matrixIdentity_23 hm, (hr s).2, mul_zero, sub_zero, matrixIdentity] at cs
  rw [(hr s).1, dist_comm, matrixIdentity] at isOpenMemTarget
  linarith [mul_le_mul_of_nonneg_left hx tendstoGtAtTop.le]
end ElimLogCondition
open ElimLogCondition

end Arithmetic.AllDegreesForm.GaussianGeometryMethod

end

end
