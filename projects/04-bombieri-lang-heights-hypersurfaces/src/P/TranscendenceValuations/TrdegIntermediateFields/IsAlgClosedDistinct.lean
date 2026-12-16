import P.TranscendenceValuations.TrdegIntermediateFields.RatFuncTrdeg
import P.TranscendenceValuations.DerivativeValuationBounds.UniformBounds2
import P.TranscendenceValuations.DerivativeValuationBounds.AdjoinEqIntermediateField
set_option autoImplicit false

namespace UniformPoints.ForallMemUnionForallMemInsertTheory.C
open Set UniformBounds IntermediateField Classical
theorem isAlgClosedDistinct (vEqZero : UniformBounds.MatrixIsHomogeneousCondition) (uniformBounds : UniformBounds.UpdateSubringCondition) (existsMvPolynomialTotalDegree : UniformBounds.IsIntegralComapCondition) (ht2Impl : UniformPoints.W.IsAlgebraicAdjoinCondition) (subgroupInProof_5 : UniformPoints.W.AddSubgroupRowCondition) : UniformPoints.C.MulIdentityValuationSubringCondition := by
  intro k K _ _ _ _ fg σ _ _
  refine ⟨fun O u i T d un hT => ?_, fun N x a a0 => ?_⟩
  · obtain ⟨⟨h, -, h1, h2⟩, etaleLam⟩ := existsMvPolynomialTotalDegree k K fg σ O u i d
    obtain ⟨θ, χ, top, etaleLam⟩ := etaleLam un
    obtain ⟨D, f, -⟩ := (vEqZero k K fg σ u d.1).1
    obtain ⟨⟨-, o⟩, uo, -⟩ := uniformBounds k K fg σ O u i d
    obtain ⟨η, m, evalEqSuccAbove⟩ := adjoinEqTop_14 O top
    obtain ⟨A, s, hA⟩ := intermediateFieldAlgebraicNumbers d o f etaleLam top (insert η (insert h⁻¹ (T ∪ Finset.univ.image u))) (by
      simp only [Finset.forall_mem_insert, Finset.forall_mem_union, Finset.forall_mem_image]
      exact ⟨m, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one]), hT, fun j _ => uo j⟩)
    replace evalEqSuccAbove : ∀ S : Set K, ↑A ⊆ S → adjoin k S = ⊤ := fun S l => evalEqSuccAbove S (l (s (by simp))) fun j => l (s (by simp))
    refine ⟨A, fun t m => s (by simp [m]), d, un, ⟨fun j => s (by simp), D, f, fun j a m => ht2Impl k K fg σ u D f A
      ⟨fun y => isAlgebraic_algebraMap (⟨y, (evalEqSuccAbove _ subset_rfl).ge trivial⟩ : adjoin k (A : Set K))⟩ _ fun U p => ?_⟩, fun a m => (hA a m).1, fun U l d' => (h2 U d').resolve_right fun v => ?_⟩
    · obtain ⟨l, w, e, q, -⟩ := id p
      have o' := (uniformBounds k K fg σ U w e q).1.2
      exact (subgroupInProof_5 k K fg σ A U (D j) p).1 (Algebra.adjoin k (A : Set K)) (fun b y => Algebra.subset_adjoin y) (evalEqSuccAbove _ Algebra.subset_adjoin)
        (fun b y => ⟨intermediateFieldGt o' l b y, detMembership (D j) Algebra.subset_adjoin (fun c z => (hA c z).2 j) b y⟩) a trivial (m U o' l)
    · have := (U.valuation_le_one_iff _).2 (l h⁻¹ (s (by simp)))
      rw [map_inv₀, inv_le_one₀ (U.valuation.pos_iff.2 (O.valuation.ne_zero_iff.1 (h1.trans_ne one_ne_zero)))] at this
      exact v.not_ge this
  · refine (finite_iUnion fun z : Fin N × σ × (σ → Fin N) => subringInProof_8 (u := Function.update (fun j => x (z.2.2 j) / x z.1) z.2.1 a) (i := z.2.1) fg fun O d =>
      (existsMvPolynomialTotalDegree k K fg σ O _ _ d).1.imp fun _ q => q.2).subset ?_
    rintro O ⟨v, c, -, -, u, i, d, q⟩
    have : Nonempty (Fin N) := ⟨c⟩
    choose! J hJImpl using q
    refine mem_iUnion.2 ⟨(c, i, J), ?_⟩
    have := IsAlgebraicFieldHomCongrTheory.valuationEqOne_6 d a0 v
    rwa [adjoinEqIntermediateField (w := fun j => x (J j) / x c) hJImpl] at this
end UniformPoints.ForallMemUnionForallMemInsertTheory.C
