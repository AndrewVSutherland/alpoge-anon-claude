import P.TranscendenceValuations.ComputableDegreeBounds.ScalarColumnImage
import P.TranscendenceValuations.ComputableDegreeBounds.UniformPoints12

set_option autoImplicit false
noncomputable section
namespace UniformPoints.FinsumEqSingleUnitsSmulTheory
open MvPolynomial IntermediateField Set UniformPoints.IsTranscendenceBasisTopTheory
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl)
open ValuationHeightToolkit (colLeSpan)
variable {F k K L L₀ : Type} [Field F] [Field k] [Field K] [Field L] [Field L₀] [CharZero F] [IsAlgClosed F] [Algebra F k] [Algebra k K] [Algebra k L] [Algebra F L] [IsScalarTower F k L]
  [Algebra F L₀] (iL : L₀ →ₐ[F] L) {j : K →ₐ[k] L} {m C N s r : ℕ} {infinitePlaceInProof : Fin C → F} {mvPolynomialInProof_1018 : Fin N → L₀} {f : Option (Fin r) → K}
omit [CharZero F] [IsAlgClosed F] in
theorem comapIffValuation_2 (W : IntermediateField F L) (i : Fin C) : (algebraMap k L ∘ algebraMap F k ∘ infinitePlaceInProof) i ∈ W := by
  have := W.algebraMap_mem (infinitePlaceInProof i)
  rwa [IsScalarTower.algebraMap_apply F k L] at this
theorem sMemEval (up : UniformPoints.LieFinrankCondition) [Algebra F K] [IsScalarTower F k K] {K₀ : Type} [Field K₀] [Algebra F K₀] (iK : K₀ →ₐ[F] K) (j₀ : K₀ →ₐ[F] L₀) (hj : ∀ a, iL (j₀ a) = j (iK a))
    {specCommRingCat_9 : Fin s ⊕ Fin r → K₀} (yMemV : adjoin F (range specCommRingCat_9) = ⊤) (uniformPointsSucc : AdjoinRangeCondition m (algebraMap F k ∘ infinitePlaceInProof) (iL ∘ mvPolynomialInProof_1018) j (iK ∘ specCommRingCat_9) f) : ∃ f₀, AdjoinRangeCondition m infinitePlaceInProof mvPolynomialInProof_1018 j₀ specCommRingCat_9 f₀ := by
  obtain ⟨top, tb, ind, hy, valuationIdentity_7⟩ := uniformPointsSucc
  choose f₀ efImpl using fun o => powMemIntermediateField (hy.2.2.2.2 o) ((j.restrictScalars F).comp iK).fieldRange (Sum.rec (comapIffValuation_2 _) fun i => ⟨specCommRingCat_9 i, rfl⟩)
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
  exact ⟨f₀, yMemV, hIsTranscendenceBasisIdentity, hAlgebraicIndependentIdentity_3, hy₀, fun o p => valuationIdentity_7 o (up F k K K₀ iK inferInstance fr _ _ m _ p)⟩
theorem totalDegreeIffEval (up : UniformPoints.LieFinrankCondition) {η : Fin s ⊕ Fin r → K} (uniformPointsSucc : AdjoinRangeCondition m (algebraMap F k ∘ infinitePlaceInProof) (iL ∘ mvPolynomialInProof_1018) j η f) : ∃ (W : IntermediateField F L₀) (specCommRingCat_9 : Fin s ⊕ Fin r → W) (f₀ : Option (Fin r) → W),
    AdjoinRangeCondition m infinitePlaceInProof mvPolynomialInProof_1018 W.val specCommRingCat_9 f₀ ∧ (∀ o, iL (specCommRingCat_9 o) = j (η o)) ∧ (∀ a ∈ W, ∃ b, j b = iL a) ∧ ∀ P, P ∈ colLeSpan F specCommRingCat_9 ↔ map (algebraMap F k) P ∈ colLeSpan k η := by
  obtain ⟨_, _⟩ := tow F k K
  choose η₁ e using fun o => powMemIntermediateField (uniformPointsSucc.2.2.2.1.2.2.2.1 o).2 iL.fieldRange (Sum.rec (comapIffValuation_2 _) fun i => ⟨mvPolynomialInProof_1018 i, rfl⟩)
  obtain ⟨W, specCommRingCat_9, rfl, yMemV⟩ : ∃ (W : IntermediateField F L₀) (specCommRingCat_9 : Fin s ⊕ Fin r → W), η₁ = W.val ∘ specCommRingCat_9 ∧ adjoin F (range specCommRingCat_9) = ⊤ := by
    refine ⟨adjoin F (range η₁), fun t => ⟨η₁ t, subset_adjoin F _ (mem_range_self t)⟩, rfl, ?_⟩
    apply IntermediateField.map_injective (adjoin F (range η₁)).val
    rw [adjoin_map, ← range_comp, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    rfl
  obtain ⟨iK, hj⟩ := cardEqAlgebraMap (iL.comp W.val) (j.restrictScalars F) yMemV fun o => ⟨η o, (e o).symm⟩
  obtain rfl : η = iK ∘ specCommRingCat_9 := funext fun o => j.injective ((e o).symm.trans (hj (specCommRingCat_9 o)).symm)
  obtain ⟨f₀, d⟩ := sMemEval (j := j) iL up iK W.val (fun a => (hj a).symm) yMemV uniformPointsSucc
  refine ⟨W, specCommRingCat_9, f₀, d, e, fun a l => ⟨iK ⟨a, l⟩, hj ⟨a, l⟩⟩, fun P => ?_⟩
  change aeval specCommRingCat_9 P = 0 ↔ aeval (iK ∘ specCommRingCat_9) (map (algebraMap F k) P) = 0
  rw [aevalIdentity_196, _root_.map_eq_zero iK]

theorem uniformPoints_100 (up : UniformPoints.LieFinrankCondition) : UniformPoints.UniformPointsCondition_4 := by
  rintro ⟨c, hc, H⟩
  refine ⟨c, hc, fun σ k _ _ _ L _ _ m C N s r ξ W κ η f _ l uniformPointsSucc => ?_⟩
  obtain ⟨F, _, _, cl, zeroLocusGt, addBound_2, hS⟩ := small (countable_range fun p : Fin (c σ + 1) × Fin C => κ p.1 p.2)
  obtain ⟨_, _⟩ := tow F k L
  choose infinitePlaceInProof hCardEquiv using fun i t => hS (mem_range_self (i, t))
  clear hS
  obtain rfl : κ = fun i => algebraMap F k ∘ infinitePlaceInProof i := funext fun i => funext fun t => (hCardEquiv i t).symm
  obtain ⟨L₀, _, _, iL, mvPolynomialInProof_1018, rfl, -, hGen_2⟩ := gen F ξ
  choose W₀ specCommRingCat_9 f₀ d₀ e₁ e₂ e₃ using fun i => totalDegreeIffEval iL up (uniformPointsSucc i)
  have : CharZero L₀ := charZero_of_injective_algebraMap (algebraMap F L₀).injective
  obtain ⟨i, j, n, e, q⟩ := H σ F L₀ m C N s r mvPolynomialInProof_1018 W₀ infinitePlaceInProof specCommRingCat_9 f₀ (supIdentity L₀) l d₀
  have le : ∀ {i j}, W₀ i = W₀ j → W i ≤ W j := fun {i j} e x h => by
    have u : adjoin k (range (η i)) ≤ (W j).comap (W i).val := adjoin_le_iff.2 (range_subset_iff.2 fun o => by
      obtain ⟨b, p⟩ := e₂ j _ (e.le (specCommRingCat_9 i o).2)
      exact (show (W i).val (η i o) ∈ W j from p.trans (e₁ i o) ▸ b.2))
    exact u (x := ⟨x, h⟩) ((uniformPointsSucc i).1.ge mem_top)
  refine ⟨i, j, n, le_antisymm (le e) (le e.symm), q.imp (fun h o => (e₁ i o).symm.trans ((congrArg iL (h o)).trans (e₁ j o))) fun h p => h (Ideal.ext fun P => ?_)⟩
  rw [e₃, e₃, p]
end UniformPoints.FinsumEqSingleUnitsSmulTheory
