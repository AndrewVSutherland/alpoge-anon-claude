import P.ArithmeticHyperbolicity.ModelsAndBlowups.HyperbolicFiniteCondition
import P.ArithmeticHyperbolicity.ModelsAndBlowups.BaseIffCardIdentity
import P.ArithmeticHyperbolicity.ModelsAndBlowups.ExistsSpanEqMaximalIdealCardEqRingKrullDim

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic.V.SchemeSetting Arithmetic.Hyperbolic.IsOpenImmersionIdealSheafDataTheory

namespace Arithmetic.Hyperbolic

theorem specEqChart (hIndepGt : ModelIdealCondition_4) {k K : Type} [Field k] [Field K] [Algebra k K]
    (Y : Model k K) {X X' : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of k))
    (η : Spec (CommRingCat.of K) ⟶ X) (π : X' ⟶ X) (J : X.IdealSheafData)
    (hR : ∃ ι : ∀ b, Spec (CommRingCat.of (Y.chartImpl b)) ⟶ X,
      (∀ b, IsOpenImmersion (ι b) ∧
        ι b ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y.chartImpl b))) ∧
        Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η) ∧
      (∀ x : X, ∃ b q, (ι b).base q = x) ∧
      ∀ b c (q : PrimeSpectrum (Y.chartImpl b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
        (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.chartImpl b) ∉ q.asIdeal)
    (hπ : FunctorialResolution.IsBlowupAlongIdealSheaf π J) (hNeInProof : Nonempty X') :
    ∃ (Y' : Model k K) (η' : Spec (CommRingCat.of K) ⟶ X'),
      (∃ ι' : ∀ b, Spec (CommRingCat.of (Y'.chartImpl b)) ⟶ X',
        (∀ b, IsOpenImmersion (ι' b) ∧
          ι' b ≫ π ≫ f = Spec.map (CommRingCat.ofHom (algebraMap k (Y'.chartImpl b))) ∧
          Spec.map (CommRingCat.ofHom (Y'.chartImpl b).val.toRingHom) ≫ ι' b = η') ∧
        (∀ x : X', ∃ b q, (ι' b).base q = x) ∧
        ∀ b c (q : PrimeSpectrum (Y'.chartImpl b)), (∃ q', (ι' c).base q' = (ι' b).base q) ↔
          (⟨Y'.x c / Y'.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y'.chartImpl b) ∉ q.asIdeal) ∧
      η' ≫ π = η ∧ ∀ b', ∃ b, Y.chartImpl b ≤ Y'.chartImpl b' := by
  obtain ⟨ι, hι, hcov, hov⟩ := hR
  have hopen : ∀ b, IsOpenImmersion (ι b) := fun b => (hι b).1
  have hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.chartImpl b).val.toRingHom) ≫ ι b = η :=
    fun b => (hι b).2.2
  obtain ⟨R, e, g, a, hga⟩ :=
    hIndepGt k K Y (fun b => idealMvPolynomial_12 J (ι b)) (powIdentity_197 ι hopen η hη hov J)
  have hne' : ∃ l, g l ≠ 0 := by
    obtain ⟨x'⟩ := hNeInProof
    obtain ⟨i, q, hq⟩ := hcov (π.base x')
    have := hopen i
    have hx : x' ∈ π ⁻¹ᵁ (ι i ''ᵁ ⊤) := ⟨q, trivial, hq⟩
    obtain ⟨l, -, -, -, -, -, hl⟩ := valueNeZero_128 hπ (hga i).2 hx
    refine ⟨l, fun h => hl (Subtype.ext ?_)⟩
    rw [(hga i).1 l, h, zero_div]
    rfl
  obtain ⟨G, hG⟩ := exists_span_eq_maximalIdeal_card_eq_ringKrullDim (fun b => idealMvPolynomial_12 J (ι b)) g a (fun b => (hga b).1)
    (fun b => (hga b).2) hne'
  refine ⟨G.cardIdentity,
    Spec.map (CommRingCat.ofHom (G.cardIdentity.chartImpl 0).val.toRingHom) ≫ homogeneousLocalizationAway_2 hπ ι G hG 0,
    ⟨homogeneousLocalizationAway_2 hπ ι G hG, fun j => ⟨isOpenImmersion_3 hπ ι hopen G hG j,
      specIdentity_11 hπ ι G hG (fun b => (hι b).2.1) j,
      specIdentity_9 hπ ι η hη G hG j⟩,
    baseIdentity_3 hπ ι hopen G hG hcov, baseIffCardIdentity hπ ι hopen η hη hov G hG⟩,
    ?_, fun j => ⟨G.inlInr_21 j, G.chartLeCardIdentity j⟩⟩
  rw [Category.assoc, arithmeticHyperbolicEq_2, specCommRingCat_2, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  exact hη (G.inlInr_21 0)

theorem hRHR : ArithmeticHyperbolicCondition_17 := by
  intro hIndepGt k K _ _ _ Y X X' f π J hR hπ hNeInProof
  obtain ⟨ι, η, hR'⟩ := hR
  obtain ⟨Y', η', ⟨ι', hR''⟩, -, -⟩ := specEqChart hIndepGt Y f η π J ⟨ι, hR'⟩ hπ hNeInProof
  exact ⟨Y', ι', η', hR''⟩

end Arithmetic.Hyperbolic
