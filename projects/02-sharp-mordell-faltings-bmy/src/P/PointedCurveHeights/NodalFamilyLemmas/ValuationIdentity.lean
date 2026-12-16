import P.PointedCurveHeights.NodalFamilyLemmas.RestrictAtlas

noncomputable section

namespace Arithmetic.SmoothCurve.NodalFamilyLemmas



namespace OfIsoCategoryStructTheory
open CategoryTheory AlgebraicGeometry

def valuationIdentity_4 (hSLImpl : SchemeOpensCondition) (Φ : NodalFamily) (P : Φ.cardCharZero) {K : Type} [Field K]
    (φ : P.A →+* K) :
    Spec (.of K) ⟶ Φ.T :=
  ((hSLImpl Φ.T P.V K).2 P.isAffineOpen φ).exists.choose

theorem isIsoEqSpec (hSLImpl : SchemeOpensCondition) (Φ : NodalFamily) (P : Φ.cardCharZero) {K : Type} [Field K]
    (φ : P.A →+* K) (a : P.A) : SchemeStalkClosedPointToCondition (valuationIdentity_4 hSLImpl Φ P φ) (V := P.V) a (φ a) :=
  ((hSLImpl Φ.T P.V K).2 P.isAffineOpen φ).exists.choose_spec a

theorem injectiveValuationIdentity (hSLImpl : SchemeOpensCondition) (Φ : NodalFamily) (P : Φ.cardCharZero) (K : Type) [Field K] :
    Function.Injective (valuationIdentity_4 hSLImpl Φ P (K := K)) := by
  intro φ ψ h
  have h1 := isIsoEqSpec hSLImpl Φ P φ
  have h2 := isIsoEqSpec hSLImpl Φ P ψ
  rw [h] at h1
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((hSLImpl Φ.T P.V K).1 (valuationIdentity_4 hSLImpl Φ P ψ)).1 hV
  ext a
  exact (((hχ a).1 _).1 (h1 a)).symm.trans (((hχ a).1 _).1 (h2 a))

theorem symMemGen (hSLImpl : SchemeOpensCondition) (Φ : NodalFamily) (P : Φ.cardCharZero) {K : Type} [Field K]
    (φ : P.A →+* K) (g : P.A) (hg : φ g ≠ 0) :
    comapAlgebraMap (valuationIdentity_4 hSLImpl Φ P φ) ∈ Φ.T.basicOpen (U := P.V) g := by
  have h1 := isIsoEqSpec hSLImpl Φ P φ
  obtain ⟨hV, -⟩ := h1 0
  obtain ⟨χ, hχ⟩ := ((hSLImpl Φ.T P.V K).1 (valuationIdentity_4 hSLImpl Φ P φ)).1 hV
  rw [← (hχ g).2, ((hχ g).1 _).1 (h1 g)]
  exact hg

end OfIsoCategoryStructTheory

theorem fibGenerates : SpecConditionCondition_3 := by
  intro G hSLImpl analyticAtInProof_74 logHeightInProof_9 Φ P g hMod hValuationIdentity_2 K L _ _ _ _ hTr
  have fib : ∀ φ ∈ {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, GeneratesInProof t ρ},
      ∃ F : Φ.ModelValuationSubringFieldAdjoinData K, F.t = OfIsoCategoryStructTheory.valuationIdentity_4 hSLImpl Φ P φ ∧
        Nonempty (F.C.field ≃ₐ[K] L) := by
    rintro φ ⟨hg, ρ, hρ⟩
    obtain ⟨F, hF⟩ := analyticAtInProof_74 Φ K _ (hValuationIdentity_2 _ (OfIsoCategoryStructTheory.symMemGen hSLImpl Φ P φ g hg))
    refine ⟨F, hF, logHeightInProof_9 Φ K F P L φ ρ ?_ hρ hTr⟩
    intro a
    rw [hF]
    exact OfIsoCategoryStructTheory.isIsoEqSpec hSLImpl Φ P φ a
  rcases Set.eq_empty_or_nonempty
      {t : P.A →+* K | t g ≠ 0 ∧ ∃ ρ : P.B →+* L, GeneratesInProof t ρ} with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact Set.finite_empty
  obtain ⟨F₀, -, ⟨e₀⟩⟩ := fib φ₀ h₀
  refine (Set.Finite.preimage (OfIsoCategoryStructTheory.injectiveValuationIdentity hSLImpl Φ P K).injOn
    (hMod K F₀.C)).subset ?_
  intro φ hφ
  obtain ⟨F, hF, ⟨e⟩⟩ := fib φ hφ
  obtain ⟨i, hi⟩ := (G.birationalInProof_31 K F.C F₀.C).2 ⟨e.trans e₀.symm⟩
  refine ⟨CategoryTheory.CategoryStruct.comp i.inv F.i, ?_⟩
  show CategoryTheory.IsPullback _ _ _ (OfIsoCategoryStructTheory.valuationIdentity_4 hSLImpl Φ P φ)
  rw [← hF]
  exact F.isPullback.of_iso i (CategoryTheory.Iso.refl _) (CategoryTheory.Iso.refl _)
    (CategoryTheory.Iso.refl _) (by simp) (by simp [hi]) (by simp) (by simp)

end Arithmetic.SmoothCurve.NodalFamilyLemmas
