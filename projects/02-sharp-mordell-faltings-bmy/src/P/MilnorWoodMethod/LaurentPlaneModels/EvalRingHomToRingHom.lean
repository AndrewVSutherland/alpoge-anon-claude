import P.MilnorWoodMethod.LaurentPlaneModels.Isomorphic

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem evalRingHomToRingHom : LiftConeConditionCondition_3 := by
  intro cl g P hP S G C hC hc
  obtain ⟨p₀⟩ := hP
  let ev : P → S →+* ℂ := fun p => (Pi.evalRingHom (fun _ => ℂ) p).comp S.val.toRingHom
  have hmem : ∀ (j : ℕ) (n : ℤ), (fun p => ((C p).f j).coeff n) ∈ S := fun j n => by
    simpa [MvPolynomialPolynomialConstBallData.c] using hc j (n + j)
  have valuationWithZero_4 : ∀ p (j : ℕ), AbsoluteValueMvPolynomialCondition (j + 2 * g : ℕ) ((C p).f j) := fun p j n hn =>
    (cl g ℂ (C p) (hC p).1).2.2.1 j n (by omega) (by omega)
  let f₀ : ℕ → S⸨X⸩ := fun j => HahnSeries.ofSuppBddBelow (fun n => ⟨_, hmem j n⟩) ⟨-(j + 2 * g : ℕ), fun n hn =>
    not_lt.1 fun h => hn (Subtype.ext (funext fun p => valuationWithZero_4 p j n h))⟩
  have hmapImpl : ∀ p j, tagInProof (ev p) (f₀ j) = (C p).f j := fun p j => HahnSeries.ext rfl
  have fIdentity : ∀ y z : S⸨X⸩, (∀ p, tagInProof (ev p) y = tagInProof (ev p) z) → y = z := fun y z h =>
    HahnSeries.ext (funext fun n => Subtype.ext (funext fun p => congrArg (·.coeff n) (h p)))
  refine ⟨⟨G, f₀⟩, ⟨(hC p₀).2 ▸ (hC p₀).1.card, (hC p₀).2 ▸ (hC p₀).1.range, fIdentity _ _ fun p => ?_,
    fun j hj => fIdentity _ _ fun p => ?_, fun j hj i hi => Subtype.ext (funext fun p => ?_), fun i j => ?_⟩, fun p => ?_⟩
  · rw [hmapImpl, map_one, (hC p).1.one]
  · rw [hmapImpl, map_zero, (hC p).1.zero j ((hC p).2 ▸ hj)]
  · refine ((hC p).1.mvPolynomialEqCoeff j ((hC p).2 ▸ hj) i ((hC p).2 ▸ hi)).trans ?_
    split_ifs <;> rfl
  · have h : f₀ i * f₀ j = ∑ l ∈ Finset.range ((i + 2 * g) + (j + 2 * g) + 1),
        (f₀ i * f₀ j).coeff (-(l : ℤ)) • f₀ l := fIdentity _ _ fun p => by
      have hy : tagInProof (ev p) (f₀ i * f₀ j) = (C p).f i * (C p).f j := by rw [map_mul, hmapImpl, hmapImpl]
      rw [hy, (cl g ℂ (C p) (hC p).1).2.1 _
        (mul_mem (Algebra.subset_adjoin ⟨i, rfl⟩) (Algebra.subset_adjoin ⟨j, rfl⟩)) ((i + 2 * g) + (j + 2 * g))
        (by rw [Nat.cast_add]; exact (valuationWithZero_4 p i).mul (valuationWithZero_4 p j)), map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [tagIdentity_5, hmapImpl, ← hy]; rfl
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · exact congrArg₂ MvPolynomialPolynomialConstBallData.mk (hC p).2.symm (funext (hmapImpl p))

end Arithmetic.MilnorWood.PointedCurveAlgebra
