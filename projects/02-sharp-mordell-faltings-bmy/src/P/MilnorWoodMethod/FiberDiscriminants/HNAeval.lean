import P.MilnorWoodMethod.FiberDiscriminants.CoeffEqMonic
import P.MilnorWoodMethod.FiberDiscriminants.ExistsCoeffConditionMulSucc
import P.MilnorWoodMethod.FiberDiscriminants.EvalIdentity

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

section
variable {R : Type} [CommRing R] {k m e : ℕ} {φ y : R⸨X⸩} {n : Fin k → ℕ} {b : Fin k → R⸨X⸩}
  {N : Matrix (Fin k) (Fin k) R[X]}

theorem MonicCoeffConditionInjMulAddModData.traceEqZero_18 (hb : MonicCoeffConditionInjMulAddModData n b) (hφ : CoeffCondition_2 k φ) (hy : AbsoluteValueMvPolynomialCondition m y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') (he : m < e * k) : N.trace.coeff e = 0 := by
  rw [Matrix.trace, finsetSum_coeff]
  refine Finset.sum_eq_zero fun l _ => hb.coeffEqZero_2 (q := N l) (m := m + n l) hφ ?_ (by push_cast; omega)
  exact hN l ▸ hy.mul (hb.monic l).arithmeticInProof_124

theorem MonicCoeffConditionInjMulAddModData.traceEqK (hb : MonicCoeffConditionInjMulAddModData n b) (hφ : CoeffCondition_2 k φ) (hy : CoeffCondition_2 (e * k) y)
    (hN : ∀ l, y * b l = ∑ l', aeval φ (N l l') * b l') : N.trace.coeff e = k := by
  have h : ∀ l, (N l l).coeff e = 1 := fun l => by
    have hm := hy.mul (hb.monic l)
    rw [hN l] at hm
    exact (hb.qExpansionIdentity (q := N l) hφ hm.arithmeticInProof_124).symm.trans hm.1
  simp [Matrix.trace, h]

end

theorem hNAeval : ArithmeticCondition_124 := by
  intro _ _ k m hk
  obtain ⟨c, hc, hdetImpl⟩ := coeffEqMonic k m hk
  refine ⟨c, hc, fun A γ φ f h hA hφ hf hh => ?_⟩
  obtain ⟨n, b, hn, hb⟩ := existsCoeffConditionMulSucc hA hk hφ hf
  choose N hN using fun a a' => hb.isUnitEqFinsupp fun l => h a * h a' * b l
  have hN' : ∀ a a' l, ((h a).1 * (h a').1) * (b l).1 = ∑ l', aeval φ.1 (N a a' l l') * (b l').1 := fun a a' l => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, polynomialIdentity_6] using congrArg Subtype.val (hN a a' l)
  have hm : ∀ a a' : Fin k, CoeffCondition_2 (2 * m + a + a') ((h a).1 * (h a').1) := fun a a' => by
    rw [show 2 * m + a + a' = m + a + (m + a') by omega]
    exact (hh a).mul (hh a')
  obtain ⟨D, hD, hd, hG⟩ := hdetImpl (Matrix.of fun a a' => (N a a').trace)
    (fun a a' e he => hn.traceEqZero_18 hφ (hm a a').arithmeticInProof_124 (hN' a a') he)
    fun a a' e he => hn.traceEqK hφ (he ▸ hm a a') (hN' a a')
  refine ⟨D, hD, hd, fun T hT => ?_⟩
  rw [← eval_C_mul, ← hG, ← coe_evalRingHom, RingHom.map_det, cardEqT]
  congr 1
  ext a a'
  simpa using ptsEqTrace hk hT (hb.valueNeZero_71 hk hT) (hN a a')

end Arithmetic.MilnorWood.PointedCurveAlgebra
