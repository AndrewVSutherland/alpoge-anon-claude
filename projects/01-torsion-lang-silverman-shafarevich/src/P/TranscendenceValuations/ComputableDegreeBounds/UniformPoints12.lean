import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.TranscendenceValuations.ComputableDegreeBounds.AndCongrRightMapEqZero
import P.TranscendenceValuations.ComputableDegreeBounds.ElimEqZero
import P.TranscendenceValuations.ComputableDegreeBounds.DepIdentity
import P.TranscendenceValuations.ComputableDegreeBounds.CountableCardinalMkLeMax

set_option autoImplicit false
noncomputable section
namespace UniformPoints.IsTranscendenceBasisTopTheory
open MvPolynomial IntermediateField Set
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl)
open ValuationHeightToolkit (colLeSpan)

theorem filterInProof_39 {K L : Type} [Field K] [Field L] (φ : K →+* L) {m C N s r : ℕ} {κ : Fin C → K} {ξ : Fin N → K} {η : Fin s ⊕ Fin r → K} {f : Option (Fin r) → K}
    (h : filterInProof_5 m (φ ∘ κ) (φ ∘ ξ) (φ ∘ η) (φ ∘ f)) : filterInProof_5 m κ ξ η f := by
  obtain ⟨a, b, c, d, e⟩ := h
  refine ⟨a, b, (map_ne_zero φ).1 c, fun o => ⟨(SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.vanishingIdealIff φ _).1 ?_, (SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.isHomogeneousEqEval φ).1 ?_⟩, fun o => (SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.isHomogeneousEqEval φ).1 ?_⟩
  · rw [Sum.comp_elim]
    exact (d o).1
  · rw [Sum.comp_elim]
    exact (d o).2
  · rw [Sum.comp_elim]
    exact e o
theorem algebraMapIdentity_96 {K L : Type} [Field K] [Field L] (φ : K →+* L) {C : ℕ} (N : ℕ) (κ : Fin C → K) (e : ℕ → K) (i : ℕ) : mvPolynomialEqAeval N (φ ∘ κ) (φ ∘ e) i = φ ∘ mvPolynomialEqAeval N κ e i :=
  funext fun j => by simp [mvPolynomialEqAeval]

theorem uniformPoints_26 (up : UniformPoints.LieFinrankCondition) : UniformPoints.CoreUniformCondition := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ K L _ _ _ _ j m C N s r κ ξ η f _ l uniformPointsSucc Ω _ _ ρ e pts id => ?_⟩
  obtain ⟨top, tb, ind, hy, valuationIdentity_7⟩ := uniformPointsSucc
  obtain ⟨F, _, _, cl, zeroLocusGt, addBound_2, hS⟩ := small ((countable_range κ).union (countable_range (ρ ∘ e)))
  obtain ⟨_, _⟩ := tow F k K
  obtain ⟨_, _⟩ := tow F k L
  choose infinitePlaceInProof hCardEquiv using fun i => hS (Or.inl (mem_range_self i))
  obtain ⟨Ω₀, _, letIResidueField_2, ρ₀, e₀, eeImpl⟩ := aevalEqRange ρ (algebraMap F k) e fun n => hS (Or.inr (mem_range_self n))
  clear hS
  obtain rfl : κ = algebraMap F k ∘ infinitePlaceInProof := funext fun i => (hCardEquiv i).symm
  obtain ⟨K₀, _, _, iK, specCommRingCat_9, rfl, yMemV, -⟩ := gen F η
  obtain ⟨L₀, _, _, iL, mvPolynomialInProof_1018, rfl, -, hGen_2⟩ := gen F ξ
  have e1 : ∀ (W : IntermediateField F L) i, (algebraMap k L ∘ algebraMap F k ∘ infinitePlaceInProof) i ∈ W := fun W i => by
    have := W.algebraMap_mem (infinitePlaceInProof i)
    rwa [IsScalarTower.algebraMap_apply F k L] at this
  obtain ⟨j₀, hj⟩ := cardEqAlgebraMap ((j.restrictScalars F).comp iK) iL yMemV fun o => powMemIntermediateField (hy.2.2.2.1 o).2 _ (Sum.rec (e1 _) fun i => ⟨mvPolynomialInProof_1018 i, rfl⟩)
  choose f₀ efImpl using fun o => powMemIntermediateField (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (e1 _) fun i => ⟨specCommRingCat_9 i, rfl⟩)
  obtain rfl : f = iK ∘ f₀ := funext fun o => (j.injective (efImpl o)).symm
  have hy₀ : filterInProof_5 m (algebraMap F L₀ ∘ infinitePlaceInProof) mvPolynomialInProof_1018 (j₀ ∘ specCommRingCat_9) (j₀ ∘ f₀) := filterInProof_39 (iL : L₀ →+* L) (by
    rw [show (iL : L₀ →+* L) ∘ algebraMap F L₀ ∘ infinitePlaceInProof = algebraMap k L ∘ algebraMap F k ∘ infinitePlaceInProof from funext fun i => (iL.commutes _).trans (IsScalarTower.algebraMap_apply F k L _),
      show (iL : L₀ →+* L) ∘ j₀ ∘ specCommRingCat_9 = j ∘ iK ∘ specCommRingCat_9 from funext fun i => hj _, show (iL : L₀ →+* L) ∘ j₀ ∘ f₀ = j ∘ iK ∘ f₀ from funext fun i => hj _]
    exact hy)
  have hIsTranscendenceBasisIdentity : IsTranscendenceBasis F (specCommRingCat_9 ∘ .inr) := isTranscendenceBasisInProof_10 (algebraicIndependent_16 (K := k) iK tb.1) yMemV fun o =>
    isAlgebraicInProof_37 (y := Sum.elim (algebraMap F K₀ ∘ infinitePlaceInProof) (specCommRingCat_9 ∘ .inr)) ((SmoothHypersurfaces.EffectiveFormImpl.fEqFinrank.vanishingIdealIff (j₀ : K₀ →+* L₀) _).1 (by
      rw [Sum.comp_elim, show (j₀ : K₀ →+* L₀) ∘ algebraMap F K₀ ∘ infinitePlaceInProof = algebraMap F L₀ ∘ infinitePlaceInProof from funext fun i => j₀.commutes _]
      exact (hy₀.2.2.2.1 o).1)) _ (Sum.rec (fun i => IntermediateField.algebraMap_mem _ (infinitePlaceInProof i)) fun i => subset_adjoin F _ (mem_range_self i))
  have fr : UniformBounds.LeadInlCarrier k iK := ⟨top_le_iff.1 (top ▸ adjoin.mono _ _ _ (range_comp_subset_range _ _)), tb.cardinalMk_eq_trdeg.symm.trans hIsTranscendenceBasisIdentity.cardinalMk_eq_trdeg⟩
  have hAlgebraicIndependentIdentity_3 : AlgebraicIndependent F fun i => f₀ (some i) / f₀ none := algebraicIndependent_16 (K := k) iK (by
    rw [show (iK ∘ fun i => f₀ (some i) / f₀ none) = fun i => (iK ∘ f₀) (some i) / (iK ∘ f₀) none from funext fun i => map_div₀ iK _ _]
    exact ind)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  have : CharZero Ω₀ := letIResidueField_2.charZero
  have e2 : ∀ i P, aeval (mvPolynomialEqAeval N (algebraMap F k ∘ infinitePlaceInProof) (ρ ∘ e) i) (map (algebraMap F k) P) = algebraMap F k (aeval (mvPolynomialEqAeval N infinitePlaceInProof (ρ₀ ∘ e₀) i) P) := fun i P => by
    rw [eeImpl, algebraMapIdentity_96]
    exact aevalIdentity_196 k (Algebra.ofId F k) _ P
  obtain ⟨n, hn, P, instProperSpaceMatrix, derivationSubmodule, hP⟩ := H σ F K₀ L₀ j₀ m C N s r infinitePlaceInProof mvPolynomialInProof_1018 specCommRingCat_9 f₀ (supIdentity L₀) l ⟨yMemV, hIsTranscendenceBasisIdentity, hAlgebraicIndependentIdentity_3, hy₀, fun o p => valuationIdentity_7 o (up F k K K₀ iK cl fr _ _ m _ p)⟩ Ω₀ ρ₀ e₀
    (UniformBounds.ToRatAlgebraDivisionRingTheory.adjoinSubalgebra letIResidueField_2.toRatAlgHom pts) fun i P p => (map_eq_zero (algebraMap F k)).1 ((e2 i P).symm.trans (id i (show aeval (iL ∘ mvPolynomialInProof_1018) (map (algebraMap F k) P) = 0 by
      rw [aevalIdentity_196, show aeval mvPolynomialInProof_1018 P = 0 from p, map_zero])))
  refine ⟨n, hn, map (algebraMap F k) P, fun p => instProperSpaceMatrix ((map_eq_zero iL).1 ((aevalIdentity_196 k iL mvPolynomialInProof_1018 P).symm.trans p)), ?_, fun i p => (e2 i P).trans ?_⟩
  · exact (Finset.sup_mono (support_map_subset _ P)).trans derivationSubmodule
  · exact (map_eq_zero _).2 (hP i p)
end UniformPoints.IsTranscendenceBasisTopTheory
