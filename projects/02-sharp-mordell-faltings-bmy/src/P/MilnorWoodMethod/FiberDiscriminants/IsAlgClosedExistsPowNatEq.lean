import P.MilnorWoodMethod.FiberDiscriminants.AevalEqPolynomial
import P.MilnorWoodMethod.FiberDiscriminants.DetNeZero
import P.MilnorWoodMethod.FiberDiscriminants.SubmoduleCondition

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem isAlgClosedExistsPowNatEq_5 : ArithmeticCondition_493 := by
  intro hC hG hF hD hOneEqBy hi'0InProof g k d hk
  obtain ⟨c₀, hc₀, hi'0InProof⟩ := hi'0InProof k (2 * g) hk
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq (c₀ : ℂ) two_pos
  refine ⟨c, fun h => hc₀ (by rw [h, zero_pow two_ne_zero] at hc; exact_mod_cast hc.symm), ?_⟩
  intro R _ C φ f h hV hφ hf hm _ hh
  obtain ⟨χ, I, hχ, hI⟩ := aevalEqPolynomial_5 hOneEqBy hV hk hφ hm
  refine ⟨I h, I fun i => f ^ (i : ℕ), fun a i => I (Function.update (fun i => f ^ (i : ℕ)) i (h a)), ?_⟩
  intro ρ φ' f' h' u hφ' hf' hh' hu T hT
  have hV' := ((hC g R C hV).2.2.2.2 ℂ ρ).1
  have hA := hG.1 g _ hV'
  obtain ⟨⟨b, hb⟩, -⟩ := hF _ g k φ' f' hA hk hu.1 hu.2.1
  let e : Fin k → (C.map ρ).ring := fun a => ⟨(C.map ρ).f (2 * g + a), subsetAdjoinMem _ _⟩
  obtain ⟨M, hM⟩ := hb.isUnitEqFinsupp e
  obtain ⟨N, hN⟩ := hb.isUnitEqFinsupp h'
  obtain ⟨N', hN'⟩ := hb.isUnitEqFinsupp fun i => f' ^ (i : ℕ)
  obtain ⟨c', hc', hdetImpl, hI⟩ := hI ρ φ' b e M hφ' hb (fun _ => rfl) hM
  obtain ⟨D, hD', -, hg⟩ := hi'0InProof _ g φ' f' e hA hu.1 hu.2.1 fun a => coeffCondition_3 hC hV' (Nat.le_add_right _ _)
  have hpowImpl : ∀ i : Fin k, (f' ^ (i : ℕ)).1 = (f ^ (i : ℕ)).map ρ := fun i => by
    rw [← tagIdentity_4, map_pow, tagIdentity_4, ← hf', Subalgebra.coe_pow]
  have hE := hI _ _ N' (fun i => pow_mem hf _) hpowImpl hN'
  refine ⟨?_, fun h0 => detNeZero_19 hF hA hk hu hN' hT ?_, fun x hx a => ?_⟩
  · rw [(hD _ g k φ' f' hA hk hu.1 hu.2.1).2.1 b h' N T hN, hI h h' N hh hh' hN, eval_mul, eval_C, eval_map]
    have := powEqEval_2 hF hD hA hk hu hb hM (hχ.map ρ) hD' hdetImpl hg hT
    rw [← hc] at this
    linear_combination (I h).eval₂ ρ T ^ 2 * this
  · rw [hE, eval_mul, eval_map, h0, mul_zero]
  · have hP : ∀ i, (N'.updateRow i (N a)).det =
        Polynomial.C c' * (I (Function.update (fun i => f ^ (i : ℕ)) i (h a))).map ρ := fun i => by
      refine hI _ (Function.update (fun i => f' ^ (i : ℕ)) i (h' a)) _ (fun j => ?_) (fun j => ?_) fun j => ?_
      all_goals rcases eq_or_ne j i with rfl | hj
      · simpa using hh a
      · simpa [hj] using pow_mem hf _
      · simpa using hh' a
      · simpa only [Function.update_of_ne hj] using hpowImpl j
      · simpa using hN a
      · simpa only [Function.update_of_ne hj, Matrix.updateRow_ne hj] using hN' j
    have := congrArg x (aevalIdentity_68 hN' (hN a))
    rw [aevalEqEval_7 hx, map_mul, aevalEqEval_5, show x φ' = T from hx, hE] at this
    simp only [hP, eval_mul, eval_C, eval_map, map_pow, mul_assoc, ← Finset.mul_sum] at this
    exact mul_left_cancel₀ hc' this

end Arithmetic.MilnorWood.PointedCurveAlgebra
