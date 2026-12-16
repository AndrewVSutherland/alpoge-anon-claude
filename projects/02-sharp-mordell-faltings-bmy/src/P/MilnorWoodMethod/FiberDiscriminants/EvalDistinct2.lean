import P.MilnorWoodMethod.FiberDiscriminants.CIdentity
import P.MilnorWoodMethod.FiberDiscriminants.EvalDistinct
import P.MilnorWoodMethod.FiberDiscriminants.SubmoduleCondition

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

private theorem pEqQ_28 {c c' : ℂ} {P Q : ℂ[X]} (hc : c ≠ 0) (hP : P.Monic) (hQ : Q.Monic)
    (h : C c * P = C c' * Q) : P = Q := by
  obtain rfl : c = c' := by simpa [hP.leadingCoeff, hQ.leadingCoeff] using congrArg leadingCoeff h
  exact mul_left_cancel₀ (C_ne_zero.2 hc) h

theorem evalDistinct_20 : ArithmeticCondition_535 := by
  intro cl existsCastSubmatrix fl dl lt ld g k d hk hd
  obtain ⟨c, hc, hL⟩ := ld k (2 * g) hk
  refine ⟨c, hc, fun R _ C φ f hC hφ hf measurableInProof_43 hfm => ?_⟩
  obtain ⟨χ, hχ, hq, hχ'⟩ := lt g k R C φ hC hk hφ measurableInProof_43
  obtain ⟨e, he⟩ := cIdentity_19 measurableInProof_43 hfm
  obtain ⟨G, hG⟩ := evalDistinct_23 hk (fun a : Fin k => subsetAdjoinMem C (2 * g + a)) hq
  refine ⟨e, G /ₘ χ ^ (k + 2), fun ρ φ' f' h₁ h₂ => ?_⟩
  have hV := ((cl g R C hC).2.2.2.2 ℂ ρ).1
  have hA := existsCastSubmatrix.1 g _ hV
  have hφ' : CoeffCondition_2 k φ'.1 := h₁ ▸ measurableInProof_43.map ρ
  have hf' : CoeffCondition_2 (k + 1) f'.1 := h₂ ▸ hfm.map ρ
  let h : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), subsetAdjoinMem _ _⟩
  obtain ⟨⟨b, hb⟩, ⟨c₀, hc₀, -⟩, -⟩ := fl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨⟨D, ⟨hMaxBound_2, hD⟩, -⟩, baseChangeInProof_6, transvectionInProof_6, -⟩ := dl _ g k φ' f' hA hk hφ' hf'
  obtain ⟨M, hM⟩ := hb.isUnitEqFinsupp h
  obtain ⟨hdegImpl, c₁, -, hdetImpl⟩ := hχ' ρ φ' b M h₁ hb fun a => by
    simpa only [Subalgebra.coe_mul, AddSubmonoidClass.coe_finsetSum, polynomialIdentity_6] using congrArg Subtype.val (hM a)
  obtain ⟨c₂, -, hb'⟩ := transvectionInProof_6 D b hD hb
  obtain ⟨E, rEPred_3, hE, hEImpl⟩ := hL _ g φ' f' h hA hφ' hf' fun a => coeffCondition_3 cl hV (Nat.le_add_right _ _)
  have hfull := ptsEqK fl hA hk hφ' hf'
  have hOptionEquivLeftEqBy := (hχ.map ρ).pow 2
  have hc' : (c : ℂ) ≠ 0 := Int.cast_ne_zero.2 hc
  have hWittVectorGt : E = χ.map ρ ^ 2 * D := pEqQ_28 (c' := c₁ ^ 2 * c₂) hc' rEPred_3 (hOptionEquivLeftEqBy.mul hMaxBound_2) <|
    pEqQ_5 <| hfull.mono fun T hT => by
      rw [eval_mul, eval_C, ← hEImpl T hT, baseChangeInProof_6 b h M T hM, hdetImpl, hb' T hT]
      simp only [eval_mul, eval_C, eval_pow]
      ring
  have hDd : D.natDegree = d := by
    rw [hWittVectorGt, hOptionEquivLeftEqBy.natDegree_mul hMaxBound_2, (hχ.map ρ).natDegree_pow, hdegImpl] at hE
    omega
  have mDifferentiableAt : G.map ρ = χ.map ρ ^ (k + 2) * (Polynomial.C (c : ℂ) * D) := pEqQ_5 <| by
    filter_upwards [hfull, (E.finite_setOfPred_isRoot rEPred_3.ne_zero).compl_mem_cofinite] with T hT hT'
    rw [hG ρ _ φ' h h₁ (fun _ => rfl) T hT (by rw [hEImpl T hT]; exact mul_ne_zero hc' hT'), hEImpl T hT, hWittVectorGt]
    simp only [eval_mul, eval_C, eval_pow]
    ring
  obtain rfl := he ρ _ φ' f' c₀ h₁ h₂ hc₀
  refine ⟨(ρ ∘ e, fun i => D.coeff i), ⟨hφ', hf', hc₀, ?_⟩, rfl, ?_⟩
  · rwa [coeffEqD hMaxBound_2 hDd]
  · rw [coeffEqD hMaxBound_2 hDd, map_divByMonic _ (hχ.pow _), mDifferentiableAt, Polynomial.map_pow,
      mul_divByMonic_cancel_left _ ((hχ.map ρ).pow _)]

end Arithmetic.MilnorWood.PointedCurveAlgebra
