import P.MilnorWoodMethod.LaurentPlaneModels.LinearMapEqDet
import P.MilnorWoodMethod.LaurentPlaneModels.ExistsInductionOnEmpty

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : ComputableIrreducibleCondition k d}

theorem BijectiveOfRealCondition.rankEqDet (hb : BijectiveOfRealCondition φ b) {h : Fin k → A} {M : Matrix (Fin k) (Fin k) ℂ[X]}
    (hM : ∀ a, h a = ∑ a', aeval φ (M a a') * b a') (hdetImpl : M.det ≠ 0) (N : Submodule ℂ A)
    (hN : ∀ y, y ∈ N ↔ ∃ q : Fin k → ℂ[X], y = ∑ a, aeval φ (q a) * h a) :
    Module.rank ℂ (A ⧸ N) = M.det.natDegree := by
  let L : (Fin k → ℂ[X]) →ₗ[ℂ] A :=
    { toFun := fun q => ∑ a, aeval φ (q a) * b a
      map_add' := fun q q' => by simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c q => by
        simp only [Pi.smul_apply, map_smul, smul_mul_assoc, RingHom.id_apply, Finset.smul_sum] }
  let e : (Fin k → ℂ[X]) ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective L ⟨fun _ _ => hb.matrixIdentity_162, fun y => (hb y).exists.imp fun _ h => h.symm⟩
  have hL : ∀ q, e (M.vecMulLinear q) = ∑ a, aeval φ (q a) * h a := fun q => by
    change ∑ a, aeval φ (∑ a', q a' * M a' a) * b a = _
    simp only [hM, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have hmapImpl : ((LinearMap.range M.vecMulLinear).restrictScalars ℂ).map (e : (Fin k → ℂ[X]) →ₗ[ℂ] A) = N := by
    ext y
    rw [hN]
    exact ⟨fun ⟨_, ⟨q, hq⟩, hy⟩ => ⟨q, by rw [← hL, hq]; exact hy.symm⟩,
      fun ⟨q, hq⟩ => ⟨_, ⟨q, rfl⟩, (hL q).trans hq.symm⟩⟩
  rw [← linearMapEqDet_2 M hdetImpl, ← (Submodule.Quotient.equiv _ _ e hmapImpl).rank_eq,
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).rank_eq]

end Arithmetic.MilnorWood.PointedCurveAlgebra
