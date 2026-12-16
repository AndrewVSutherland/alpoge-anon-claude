import P.MilnorWoodMethod.FiberDiscriminants.DetEqPolynomial

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem aevalIdentityMulMem : ArithmeticCondition_38 := by
  intro hL g k R _ C φ hC hk hφ hm
  choose N Q hN using fun j : SubmoduleCondition g C.cardLeDistBound => aevalIdentity_237 hL hC hk hφ hm (C.ring.mul_mem hφ (subsetAdjoinMem C j.1))
  refine ⟨(Matrix.of N).charpoly, Matrix.charpoly_monic _, fun y hy => ?_, fun ρ φ' b M hφ' hb hM => ?_⟩
  · choose q hq using aevalIdentity_240 (φ := φ) (v := fun j : SubmoduleCondition g C.cardLeDistBound => C.f j.1)
      (h := fun a : Fin k => C.f (2 * g + a)) (N := Matrix.of N) (Q := Q) fun j => by
        simpa only [algebraMapIdentity_72, Matrix.of_apply] using hN j
    obtain ⟨r, p, rfl⟩ := aevalIdentity_237 hL hC hk hφ hm hy
    refine ⟨fun a => ∑ j, Polynomial.C (r j) * q j a + (Matrix.of N).charpoly * p a, ?_⟩
    simp only [← algebraMapIdentity_72, mul_add, Finset.mul_sum, mul_left_comm _ (algebraMap R R⸨X⸩ _), hq, map_add, map_sum,
      map_mul, aeval_C, add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
  · have hC' := ((hL g R C hC).2.2.2.2 ℂ ρ).1
    rw [← Matrix.charpoly_map]
    refine ⟨(Matrix.charpoly_natDegree_eq_dim _).trans (univIdentity_8 hC), detEqPolynomial hL hC' hk
      (hφ' ▸ hm.map ρ) (N := (Matrix.of N).map ρ) (Q := fun j a => (Q j a).map ρ) (fun j => ?_) hb hM⟩
    have e := congrArg (tagInProof ρ) (hN j)
    simp only [map_mul, map_add, map_sum, tagIdentity_5, tagEqAeval] at e
    rw [hφ']
    exact e

end Arithmetic.MilnorWood.PointedCurveAlgebra
