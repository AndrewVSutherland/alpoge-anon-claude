import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

theorem IdealBirationalCondition.addEqAlgebraMap_2 (cl : CardInjectiveSupportMonomialPrimes) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (P : PlaceImpl k F) (N : ℤ) : ∃ J : F →ₗ[k] k, ∀ f, J f = P.aevalEqZero_4 P.aevalIff_4 N f := by
  obtain ⟨φ, hφ, -⟩ := cl.ratFunc_30 k F P P.aevalIff_4 (P.evalIdentity_6 cl.ratFunc_3)
  have e : ∀ f, (φ f).coeff N = P.aevalEqZero_4 P.aevalIff_4 N f := fun f => by
    have h : (Function.support fun i => P.aevalEqZero_4 P.aevalIff_4 i f).IsPWO := by
      refine (BddBelow.isWF ⟨P.valuationIdentity f, fun i hi => ?_⟩).isPWO
      by_contra h
      exact hi (if_pos (not_le.1 h))
    rw [hφ, PlaceImpl.powerSeriesExpand, dif_pos h]
  refine ⟨⟨⟨fun f => (φ f).coeff N, fun f g => by simp⟩, fun c f => ?_⟩, e⟩
  simp only [RingHom.id_apply]
  rw [Algebra.smul_def, map_mul, φ.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
    HahnSeries.coeff_smul]

theorem preLoc : FamQuantitativeCondition := by
  intro cl hm hH hR hJImpl L Ω F _ _ _ _ _ _ t ht hg X b S M hM hB n m r e hn he on hd
  obtain ⟨res, red⟩ := hR L Ω F t ht hg X b S M hM
  choose J hJ' using fun (β : S.endInProof) (N : ℤ) => IdealBirationalCondition.addEqAlgebraMap_2 cl β.2 N
  have : Finite {p : S.endInProof × ℕ // p.1 ∈ S.topIdentity ∧ p.2 ∈ Finset.Icc 1 (m p.1)} := by
    refine Set.Finite.subset (S.topIdentity ×ˢ Finset.range (S.topIdentity.sup m + 1)).finite_toSet fun p hp => ?_
    have h1 := Finset.le_sup (f := m) hp.1
    have h2 := (Finset.mem_Icc.1 hp.2).2
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨hp.1, Finset.mem_range.2 (by omega)⟩)
  obtain ⟨φ, hφ, hNeInProof⟩ := hH L (∀ i, S.K i) {p : S.endInProof × ℕ // p.1 ∈ S.topIdentity ∧ p.2 ∈ Finset.Icc 1 (m p.1)} r
    (fun l => M.ratFuncEqTop X n (e l))
    (fun p => J p.1.1 p.1.2 ∘ₗ LinearMap.mulRight L (S.gen p.1.1 ^ n) ∘ₗ LinearMap.proj p.1.1.1) fun τ => by
      obtain ⟨y, hy, hc⟩ := hJImpl L S n m (fun β N => if h : _ then τ ⟨(β, N), h⟩ else 0) hd
      refine ⟨y, ?_, fun p => ?_⟩
      · obtain ⟨q, hq, h1, rfl⟩ := hm.gEqInl L Ω F t ht hg X b S M hM hB n hn y hy
        obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 (he ▸ hq)
        choose x' hx' using fun l => res _ ((sumBound_8 on x l).trans h1)
        refine (Submodule.mem_span_range_iff_exists_fun L).2 ⟨x', funext fun v => ?_⟩
        rw [((red n v).2.2.2.2 r e).2 x x' (fun l => ?_) hx', Finset.sum_apply]
        · rfl
        · exact (((red n v).2.2.2.1 (by omega)).2 _ (he ▸ Submodule.subset_span ⟨l, rfl⟩)).trans (oneIdentity_23 on l).le
      · have := hc _ p.2.1 _ p.2.2
        rw [dif_pos p.2] at this
        exact (hJ' _ _ _).trans this
  refine ⟨φ, hφ, fun p => ⟨fun h0 => hNeInProof p ?_, ?_⟩⟩
  · simp [h0]
  · by_contra h
    exact hNeInProof p ((hJ' _ _ _).trans (if_pos (not_le.1 h)))

end Arithmetic.FunctionFieldCurves.SlopeInequality
