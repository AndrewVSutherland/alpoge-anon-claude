import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic
import P.MilnorWoodMethod.LaurentPlaneModels.ExistsInductionOnEmpty

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

private theorem BijectiveOfRealCondition.linearIndependentGt_23 (hb : BijectiveOfRealCondition φ b) (T : ℂ) :
    LinearIndependent ℂ fun (x : pts φ T) (a : Fin k) => x.1 (b a) := by
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp _ (Subtype.val_injective (p := (· ∈ pts φ T)))
  rw [linearIndependent_iff'] at hli ⊢
  refine fun s l hl => hli s l (LinearMap.ext fun y => ?_)
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ x ∈ s, l x * x.1 (b a) = 0 := fun a => by simpa using congrFun hl a
  have h2 : ∀ x : pts φ T, x.1 y = ∑ a, (q a).eval T * x.1 (b a) := fun x => by rw [hq, aevalEqEval_7 x.2]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem BijectiveOfRealCondition.pts_2 (hb : BijectiveOfRealCondition φ b) (T : ℂ) : (pts φ T).Finite :=
  (hb.linearIndependentGt_23 T).finite

theorem BijectiveOfRealCondition.ptsLeK (hb : BijectiveOfRealCondition φ b) (T : ℂ) : (pts φ T).ncard ≤ k := by
  have := (hb.pts_2 T).fintype
  have h := (hb.linearIndependentGt_23 T).fintype_card_le_finrank
  rwa [Module.finrank_fin_fun, ← Nat.card_eq_fintype_card] at h

end Arithmetic.MilnorWood.PointedCurveAlgebra
