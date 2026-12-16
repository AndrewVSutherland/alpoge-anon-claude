import P.CurvesOverFunctionFields.PluriformReduction.SpaceContinuousOnCondition
import P.CurvesOverFunctionFields.PluriformReduction.OneSigmaMkInjective
import P.CurvesOverFunctionFields.PluriformReduction.Isomorphic
import P.CurvesOverFunctionFields.PluriformReduction.Fin

namespace Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory

open Module LieDerivativeTraces
open scoped Classical NNReal

theorem placeInProof_6 : GroundValConditionCondition := by
  intro submoduleCompletion K fractionRingAlgebraMap cn smImpl rr
  have cl := submoduleCompletion.aevalEqAlgebraMap
  have arrGt : SubgroupCoreConditionCondition := by
    intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM
    have g := K.rangeEqTop L Ω F t ht X b S M hM.pre
    refine ⟨K.localRedCondition L Ω F t ht X b S M hM.pre, fun β => (g β).1, fun β => (g β).2,
      fun n hn q hq => (cn L Ω F t ht X b S M hM.pre n (by omega) q hq).2,
      fun n E hE => ⟨smImpl L Ω F t ht X b S M hM.pre n E hE, fun h y hy => ?_⟩⟩
    obtain ⟨q, hq, h⟩ := (fractionRingAlgebraMap L Ω F t ht X b S M hM.pre (fun i => (X.D (M.z i) ^ n)⁻¹) (X.R n E) _
      (fun h => inv_ne_zero (zpow_ne_zero n (K.vertex L Ω F t ht X b S M hM.pre S.pos.some).2.2) (congrFun h _))
      (cl.ratFunc_5 _ _ _) (ratFuncFin.fin cl S n _) fun q hq hvImpl => by
        simp only [← div_eq_mul_inv] at hvImpl ⊢
        exact smImpl L Ω F t ht X b S M hM.pre n E hE q hq hvImpl).2 h y hy
    simp only [← div_eq_mul_inv] at h
    exact ⟨q, hq, fun i => (h i).1, funext fun i => (h i).2⟩
  refine ⟨arrGt, ?_⟩
  intro L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n hn y hy
  have p0 : M.push 0 = 0 := funext M.pushEqZero
  have d0 : ∀ i, ((0 : ∀ i, EqnLocallyOpensToBaseData L (S.K i)) i).asIdealEqP = 0 := fun i => by simp [EqnLocallyOpensToBaseData.asIdealEqP]
  have e1 := (rr L S n 0 {i | S.d i = 0} (by simp) (fun i hi => ⟨hi, (hB.1 i).2 hi, (d0 i).ge⟩)
    (fun β hβ h => ((hB.2 β hβ).1 h).ne') fun i hi => by
      rw [d0, add_zero]
      exact mul_pos (by omega) ((hB.1 i).1.lt_of_ne' hi)).2
  simp only [d0, mul_zero, add_zero, ← Finset.mul_sum, K.degree L Ω F t ht X b S M hM.pre] at e1
  have g2 : (2 : ℤ) ≤ genusImpl Ω F := by exact_mod_cast hg
  have e2 : (n • X.K + 0).asIdealEqP = n * (2 * genusImpl Ω F - 2) := by rw [add_zero, EqnLocallyOpensToBaseData.minpolyLeNatDegree, cl.ratFunc_7]
  have e3Impl := cl.ratFunc_10 Ω F (n • X.K + 0) (by nlinarith)
  obtain ⟨q, hq, h1, h2⟩ := ((arrGt L Ω F t ht hg X b S M hM).2.2.2.2 n 0 (by simp)).2 (by
    rw [p0, Frame.R]
    zify
    linarith) y (p0 ▸ hy)
  exact ⟨q, hq, (univBound hM arrGt ht hg (by omega) hq 1).2 h1, h2⟩

end Arithmetic.FunctionFieldCurves.VertexZpowNeZeroTheory
