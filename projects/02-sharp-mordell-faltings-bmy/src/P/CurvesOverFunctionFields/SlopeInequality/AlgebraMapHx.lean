import P.CurvesOverFunctionFields.SlopeInequality.Inter
import P.CurvesOverFunctionFields.SlopeInequality.AddMonoidHomMk

namespace Arithmetic.FunctionFieldCurves.SlopeInequality

open Module TensorProduct
open scoped NNReal Classical

private theorem valuationIdentityIdentity_53 (cl : CardInjectiveSupportMonomialPrimes) (hD : PlaceValuationIdentityCondition_8) {k F : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F]
    (Y : Frame k F) (R : PlaceImpl k F) {t : F} (ht : Y.D t = 1) (h : R.valuationIdentity t ≠ 0) : Y.K R = R.valuationIdentity t - 1 := by
  have hz := R.evalIdentity_6 cl.ratFunc_3
  obtain ⟨h0, hK⟩ := Y.valuationIdentityDistinct cl.ratFunc cl.frameCondition cl.derivationCondition cl.ratFunc_9 R hz
  have := (((hD k F Y R _ hz).1 0 _ (derivationRestrictScalars ((Y.D R.aevalIff_4)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.valuationIdentityIffExp cl.unfoldVAdd]) t h).2
  rw [hK, ← R.orderIdentity cl.unfoldVAdd h0, ← this]
  simp [ht]

private theorem restrictImpl (cl : CardInjectiveSupportMonomialPrimes) {k F E : Type} [Field k] [Field F] [Algebra k F] [IrreducibleSubmoduleCondition k F] [Field E]
    [Algebra k E] [IrreducibleSubmoduleCondition k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : PlaceImpl k E) :
    ∃ y : PlaceImpl k F, (∀ f, w.oneLeFinrank 0 (i f) ↔ y.oneLeFinrank 0 f) ∧ ∀ f, y.oneLeFinrank 1 f → w.oneLeFinrank 1 (i f) := by
  have hNeInProof : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.oneLeFinrank 0 (i f) := fun f =>
      (cl.placeCondition_2 k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.algebraMapInProof_11 cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.valuationIdentityIff h0] at h1
    rw [map_inv₀, w.valuationIdentityIff (inv_ne_zero h0), w.orderIdentity cl.unfoldVAdd h0] at h2
    omega
  let y : PlaceImpl k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.hAlgebraMapMemR c), hNeInProof⟩
  have up : ∀ f, w.oneLeFinrank 0 (i f) ↔ y.oneLeFinrank 0 f := fun f => by
    rw [← cl.placeCondition_2, ← cl.placeCondition_2]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.valuationIdentityIff (inv_ne_zero h1), y.valuationIdentityIff (inv_ne_zero h0), w.orderIdentity cl.unfoldVAdd h1,
    y.orderIdentity cl.unfoldVAdd h0] at this
  rw [y.valuationIdentityIff h0] at hf
  exact Or.inr (by omega)

theorem algebraMapHx_2 : ArithmeticValuationCondition_6 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ hNeInProof
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 hNeInProof
  have rEqZero : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.frameCondition k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.ratFunc_8 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.ratFunc_4 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.ratFunc_4 k E _ rEqZero).union (cl.ratFunc_4 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨w1Impl, w2Impl⟩, submoduleExpSym, submoduleInProof_20⟩ := hw
  obtain ⟨y, y0Impl, y1Impl⟩ := restrictImpl cl hx i w
  obtain ⟨y', existsForAllDataSubmodule, analyticAtToAffine_2⟩ := restrictImpl cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have hyyImpl : y' ≠ y := by
    rintro rfl
    have h := y'.algebraMapInProof_11 cl ((y0Impl f).1 (Or.inr submoduleExpSym.ge))
    have := w.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop (y1Impl _ h) (analyticAtToAffine_2 _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.valuationIdentityIff (sub_ne_zero.2 hf)] at this
    omega
  have hl' : RedAlgebraMapMapAlgebraMapOnFunData d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.valuationIdentityIff (sub_ne_zero.2 (hx' _))).1 (w.algebraMapInProof_11 cl (Or.inr w2Impl.ge))
  have h2 := valuationIdentityIdentity_53 cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.oneLeFinrank 0 (a X.x) := ((hD k F X y' _ (y'.evalIdentity_6 cl.ratFunc_3)).1 d a hl).2.1 (hreg y' hyyImpl) _
    ((existsForAllDataSubmodule _).1 (Or.inr w2Impl.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.subEqAddNeg cl.unfoldVAdd cl.addValuationWithTop ((existsForAllDataSubmodule _).2 h3) (w.algebraMapInProof_4 cl.ratFunc _)) (i y.aevalIff_4)
    ((y0Impl _).2 (Or.inr (by rw [y.evalIdentity_6 cl.ratFunc_3]; norm_num)))
  rw [hi, y0Impl] at h4
  rcases h4 with h | h
  · rw [h, y.valuationEqWithZero] at hp
    omega
  · omega

end Arithmetic.FunctionFieldCurves.SlopeInequality
