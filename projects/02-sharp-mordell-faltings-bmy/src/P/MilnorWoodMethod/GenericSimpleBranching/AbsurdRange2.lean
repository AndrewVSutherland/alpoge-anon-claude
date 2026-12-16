import P.MilnorWoodMethod.GenericSimpleBranching.NcardEqAlgebraMap
import P.MilnorWoodMethod.GenericSimpleBranching.CoeffConditionNotMem
import P.MilnorWoodMethod.GenericSimpleBranching.CountEqLinearMap

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem absurdRange_2 : ArithmeticCondition_441 := by
  intro cl existsCastSubmatrix fl avImpl dg g k C hC hn hk
  obtain ⟨e, he⟩ := submoduleEqLinearMap cl hC
  have hA := existsCastSubmatrix.1 g C hC
  have hMatrixBound : ∀ j, 2 * g ≤ j → j ∉ C.cardLeDistBound := fun j hj h => absurd (hC.range j h).2 (not_lt.2 hj)
  have hmonImpl : ∀ j (hj : 2 * g ≤ j), CoeffCondition_2 j (e ⟨j, hMatrixBound j hj⟩).1 := fun j hj => by
    simpa using coeffConditionNotMem cl hC e he hj (hMatrixBound j hj) 0
  obtain ⟨⟨b₀, hb₀⟩, -⟩ := fl _ g k _ _ hA (by omega) (hmonImpl k (by omega)) (hmonImpl (k + 1) (by omega))
  obtain ⟨a, ha⟩ := ncardEqAlgebraMap avImpl e _ hb₀.monicEqZero_3 ((Finset.range k).subtype (· ∉ C.cardLeDistBound))
    ⟨k, hMatrixBound k (by omega)⟩
  have hφ := coeffConditionNotMem cl hC e he (by omega) (hMatrixBound k (by omega)) a
  refine ⟨_, hφ, fun β => ?_⟩
  by_contra hβ
  obtain ⟨⟨b, hb⟩, -⟩ := fl _ g k _ _ hA (by omega) hφ (hmonImpl (k + 1) (by omega))
  obtain ⟨hr, hd⟩ := dg _ k _ b β hb hn
  obtain ⟨x, x', h | h⟩ := hd (by omega)
  · have h₃ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 3 * RingHom.ker x ^ 0) = (2 + 1 : ℕ) := by
      rw [pow_zero, mul_one]
      exact (hr x x).1
    exact ha x x 3 0 2 h₃ (by simp)
      (subalgebraEqTop_2 cl existsCastSubmatrix hC e he _ (rankIdentity_4 h₃) (by omega) (by omega)) β (by simpa using h)
  · have h₄ : Module.rank ℂ (C.ring ⧸ RingHom.ker x ^ 2 * RingHom.ker x' ^ 2) = (3 + 1 : ℕ) := (hr x x').2
    exact ha x x' 2 2 3 h₄ ((ncard_insert_le _ _).trans_lt (by simp))
      (subalgebraEqTop_2 cl existsCastSubmatrix hC e he _ (rankIdentity_4 h₄) (by omega) (by omega)) β h

end Arithmetic.MilnorWood.PointedCurveAlgebra
