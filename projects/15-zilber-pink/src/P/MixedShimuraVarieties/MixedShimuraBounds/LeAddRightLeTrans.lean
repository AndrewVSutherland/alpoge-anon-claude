import P.PureShimuraVarieties.SiegelSets.SeminormedAddGroupFrequently
import P.PureShimuraVarieties.ShimuraDatumOperations.Coord

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
open Matrix PureShimura PureShimura.L PureShimura.AdelicGaloisAction PureShimuraBounds PureShimuraBounds.K
open PureShimuraBounds.SiegelSetBounds (castLeMatrix subringMonoMatrix)
variable {F : ℕ → ℕ} {R : ℕ} {D D' E : Dt}
theorem continuousInProof_2 (k) : ad D.L ℤ (Pi.single k 1) = D.L.c k := by
  simp only [ad, Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]; rfl
theorem singleSingleApply_3 {κ : Type} [DecidableEq κ] (s : mvPowerSeries_3 D R) {f : Fin D.n → κ} (i : f.Injective) (k p q) :
    |ad D.L ℤ ((Pi.single k 1 : κ → ℤ) ∘ f) p q| ≤ R := by
  obtain ⟨l, rfl⟩ | n := em (∃ l, f l = k)
  · rw [show (Pi.single (f l) 1 : κ → ℤ) ∘ f = Pi.single l 1 from funext fun j => by simp [Pi.single_apply, i.eq_iff], continuousInProof_2]
    exact s.2.1.2 l p q
  · rw [show (Pi.single k 1 : κ → ℤ) ∘ f = 0 from funext fun j => by simp [not_exists.1 n j], valueEqZero]
    exact Int.natCast_nonneg R
theorem leAddRightLeTrans {e : Fin D.n ⊕ Fin D'.n ≃ Fin E.n} (h : SubgroupZModCondition_2 e) (a : mvPowerSeries_3 D R) (b : mvPowerSeries_3 D' R) : mvPowerSeries_3 E (R + R) := by
  have l := Nat.le_add_right R R
  refine ⟨a.1.trans l, ⟨le_trans (by simpa using (Fintype.card_congr e).ge) (add_le_add a.2.1.1 b.2.1.1), fun k p q => ?_⟩, fun y => ?_⟩
  · have := h.1 ℤ ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inl) ((Pi.single k 1 : _ → ℤ) ∘ e ∘ .inr)
    rw [show degreeOfEqMinpoly e _ _ = (Pi.single k 1 : _ → ℤ) from funext (e.surjective.forall.2 (by rintro (i | i) <;> simp [degreeOfEqMinpoly]))] at this
    rw [← continuousInProof_2, this]
    have u := singleSingleApply_3 (castLeMatrix a l) (e.injective.comp Sum.inl_injective) k
    have v := singleSingleApply_3 (castLeMatrix b l) (e.injective.comp Sum.inr_injective) k
    obtain ⟨p | p, rfl⟩ := e.surjective p <;> obtain ⟨q | q, rfl⟩ := e.surjective q <;>
      simp only [AdelicGaloisAction.fromBlocksIdentity, reindex_apply, submatrix_apply, e.symm_apply_apply]
    exacts [u p q, Int.natCast_nonneg _, Int.natCast_nonneg _, v p q]
  · change IsAlgebraicSubringCondition _ (E.y₀ y.1)
    rw [h.2.2, degreeOfEqMinpoly, Function.comp_apply]
    obtain i | i := e.symm y.1
    exacts [subringMonoMatrix a.2.2 l (i, ()), subringMonoMatrix b.2.2 l (i, ())]
end MixedShimuraBounds.OfNatLeMemConnectedComponentInTheory
