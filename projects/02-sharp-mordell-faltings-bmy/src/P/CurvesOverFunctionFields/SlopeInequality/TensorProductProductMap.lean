import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem tensorProductProductMap_2 : ArithmeticValuationCondition_14 := by
  intro hC hK k F _ _ _ _ X hg Q
  have hfac : ∀ s, Q.ι s = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom k Q.Φ Q.G) Q.j
      (LinearMap.rTensor F Q.i.toLinearMap s) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul u q => simp [FrameDerivationCondition_2.algebraMapIdentity_38]
    | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]
  have hInjectiveEqToRingHom_3 : Function.Injective Q.i.toLinearMap := Q.i.toRingHom.injective
  have hrtImpl := Module.Flat.rTensor_preserves_injective_linearMap (M := F) Q.i.toLinearMap hInjectiveEqToRingHom_3
  have hinj : Function.Injective Q.ι := fun s t h => hrtImpl (Q.inj (by rw [← hfac, ← hfac]; exact h))
  have hjR : ∀ n : ℤ, ∀ q ∈ X.R n 0, Q.j q ∈ Q.Y.R n 0 := by
    intro n q hq
    have hq' : q ∈ pImpl k (n • X.K + 0) := hq
    have h1 := (hC.placeCondition k F _ _).1 hq'
    show Q.j q ∈ pImpl Q.Φ (n • Q.Y.K + 0)
    refine (hC.placeCondition Q.Φ Q.G _ _).2 fun P' => ?_
    rcases Q.maximalIdealEqLog P' with ⟨P, hP⟩ | groupInProof_3
    · have hKP := ((hK k F X hg Q).1 P' P hP).1
      have := h1 P
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hKP] at this ⊢
      by_cases hq0Impl : q = 0
      · left; rw [hq0Impl, map_zero]
      · right
        rw [hP q]
        exact this.resolve_left hq0Impl
    · have hK0 := ((hK k F X hg Q).2 P' groupInProof_3).1
      simp only [Finsupp.smul_apply, add_zero,
        smul_eq_mul, hK0, mul_zero, neg_zero]
      exact groupInProof_3 q
  refine ⟨hinj, fun n s hs => ?_, fun n hn => ?_⟩
  · refine submoduleISupInduction (p := fun s => Q.ι s ∈ Q.Y.R n 0) (fun u _ q hq => ?_) (fun s t h1 h2 => ?_) hs
    · rw [FrameDerivationCondition_2.algebraMapIdentity_38, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (hjR n q hq)
    · rw [map_add]
      exact Submodule.add_mem _ h1 h2
  · have hW : FiniteDimensional k (X.R n 0) := hC.ratFunc_5 k F _
    set rootsInProof_2 := Module.finBasis k (X.R n 0) with hbW
    set v : Fin (finrank k (X.R n 0)) → F := fun l => (rootsInProof_2 l : F) with hvdef
    have hvImpl : LinearIndependent k v := rootsInProof_2.linearIndependent.map' (X.R n 0).subtype (Submodule.ker_subtype _)
    have hind : LinearIndependent Q.Φ (fun l => Q.j (v l)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hgzImpl l
      have h1 := Module.Flat.linearIndependent_one_tmul (S := Q.Φ) hvImpl
      rw [Fintype.linearIndependent_iff] at h1
      refine h1 g ?_ l
      apply Q.inj
      rw [map_zero, ← hgzImpl, map_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.TensorProduct.productMap_apply_tmul,
        IsScalarTower.coe_toAlgHom', Algebra.smul_def]
    have hspanImpl : Submodule.span Q.Φ (Q.j '' X.R n 0) = Submodule.span Q.Φ (Set.range fun l => Q.j (v l)) := by
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨q, hq, rfl⟩
        have e1 := congrArg Subtype.val (rootsInProof_2.sum_repr ⟨q, hq⟩)
        simp only [Submodule.coe_sum, Submodule.coe_smul] at e1
        rw [← e1, map_sum]
        refine Submodule.sum_mem _ fun l _ => ?_
        rw [map_smul]
        exact Submodule.smul_of_tower_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      · rintro _ ⟨l, rfl⟩
        exact ⟨v l, (rootsInProof_2 l).2, rfl⟩
    have hfr : finrank Q.Φ (Submodule.span Q.Φ (Set.range fun l => Q.j (v l))) = finrank k (X.R n 0) := by
      rw [finrank_span_eq_card hind, Fintype.card_fin]
    have hle : Submodule.span Q.Φ (Q.j '' X.R n 0) ≤ Q.Y.R n 0 :=
      Submodule.span_le.2 (by rintro _ ⟨q, hq, rfl⟩; exact hjR n q hq)
    have matroidIsBaseIff : FiniteDimensional Q.Φ (Q.Y.R n 0) := hC.ratFunc_5 Q.Φ Q.G _
    have hgzImpl : (2 : ℤ) ≤ genusImpl k F := by exact_mod_cast hg
    have hnz : (2 : ℤ) ≤ n := hn
    have d1 : (n • Q.Y.K + 0).asIdealEqP = n * (2 * genusImpl k F - 2) := by
      rw [add_zero, mulIdentity_59, hC.ratFunc_7 Q.Φ Q.G Q.Y, Q.genusIdentity]
    have d2 : (n • X.K + 0).asIdealEqP = n * (2 * genusImpl k F - 2) := by
      rw [add_zero, mulIdentity_59, hC.ratFunc_7 k F X]
    have h1 : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = n * (2 * genusImpl k F - 2) + 1 - genusImpl k F := by
      have := hC.ratFunc_10 Q.Φ Q.G (n • Q.Y.K + 0) (by rw [d1, Q.genusIdentity]; nlinarith)
      rw [d1, Q.genusIdentity] at this
      exact this
    have h2 : (finrank k (X.R n 0) : ℤ) = n * (2 * genusImpl k F - 2) + 1 - genusImpl k F := by
      have := hC.ratFunc_10 k F (n • X.K + 0) (by rw [d2]; nlinarith)
      rw [d2] at this
      exact this
    refine (Submodule.eq_of_le_of_finrank_le hle ?_).symm
    rw [hspanImpl, hfr]
    have : (finrank Q.Φ (Q.Y.R n 0) : ℤ) = finrank k (X.R n 0) := by rw [h1, h2]
    exact_mod_cast this.le

end Arithmetic.FunctionFieldCurves.SlopeInequality
