import P.MilnorWoodMethod.LaurentPlaneModels.RankEqCardinal

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic.MilnorWood.PointedCurveAlgebra
open GenusImpl

theorem OrderEncardCondition.subalgebraToSubmodule {A A' : Subalgebra ℂ ℂ⸨X⸩} {γ δ : ℕ} (h : OrderEncardCondition A γ) (hle : A' ≤ A)
    (hδ : Module.rank ℂ (A ⧸ Subalgebra.toSubmodule (A'.comap A.val)) = δ) : OrderEncardCondition A' (γ + δ) := by
  refine ⟨fun y hy => h.1 y (hle hy), ?_⟩
  have hr := rankEqCardinal (toFunMapAdd_14 A) (Subalgebra.toSubmodule (A'.comap A.val)) fun y hy => by
    rw [show y = 0 from Subtype.ext (h.aEqZero y.2 hy)]
    exact Submodule.zero_mem _
  have hA : {j : ℕ | ∃ y, CoeffCondition_2 j (toFunMapAdd_14 A y)} = {j : ℕ | ∀ y ∈ A, y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, orderIffCoeffCondition, not_not]
    exact ⟨fun ⟨y, hy⟩ => ⟨y.1, y.2, hy⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hy⟩, hm⟩⟩
  have hA' : {j : ℕ | ∃ y ∈ Subalgebra.toSubmodule (A'.comap A.val), CoeffCondition_2 j (toFunMapAdd_14 A y)} =
      {j : ℕ | ∀ y ∈ A', y.order ≠ -j}ᶜ := by
    ext j
    rw [mem_compl_iff, mem_ofPred_eq, mem_ofPred_eq, orderIffCoeffCondition, not_not]
    exact ⟨fun ⟨y, hy, hm⟩ => ⟨y.1, hy, hm⟩, fun ⟨y, hy, hm⟩ => ⟨⟨y, hle hy⟩, hy, hm⟩⟩
  rw [hδ, hA, hA', compl_sdiff_compl] at hr
  have hsub : {j : ℕ | ∀ y ∈ A, y.order ≠ -j} ⊆ {j : ℕ | ∀ y ∈ A', y.order ≠ -j} := fun j hj y hy => hj y (hle hy)
  rw [← encard_sdiff_add_encard_of_subset hsub, h.2, ← toENat_cardinalMk, ← hr, map_natCast,
    Nat.cast_add, add_comm]

end Arithmetic.MilnorWood.PointedCurveAlgebra
