import P.PointedCurveHeights.CellHeightBounds.MaximalCells
import P.PointedCurveHeights.CellHeightBounds.CoeffConditionGePow
import P.PointedCurveHeights.CellHeightBounds.MonicEqZero
import P.PointedCurveHeights.CellHeightBounds.CoeffIsPWOSupport
import P.PointedCurveHeights.CellHeightBounds.MvPolynomial
import P.PointedCurveHeights.CellHeightBounds.CoeffMemO2

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
open NormalForms

private lemma valuationLtOne_197 (cells : TopIntSmulSubData) {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : MvPolynomialPolynomialConstBallData O g)
    (D' : MvPolynomialPolynomialConstBallData L g) (Φ : L⸨X⸩ ≃ₐ[L] L⸨X⸩) (hg : 0 < g) (hs : IsUnit (small g : O))
    (hD' : D'.IsAdmissibleImpl) (hN : D'.SubMatrixLowRelEqCases) (hiso : (D.map O.subtype).subsemiringDep D' 1 Φ)
    (hdisc : ∀ p ∈ icc_3 g, O.valuation (D'.c p.1 p.2) < 1) :
    ∃ F : ℕ → MvPolynomial (Fin 2) L,
      (∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Φ.symm (D'.f j) ∈ (D.map O.subtype).ring ∧ CoeffCondition_2 j (Φ.symm (D'.f j))) ∧
      ∀ j ∈ Set.Icc (2 * g) (4 * g),
        MvPolynomialAevalCondition_4 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
          ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1 := by
  classical
  have hModularFormIdentity : ∀ i ∈ Set.Icc (2 * g) (4 * g + 1), ∀ w : ℕ, 0 < w → w ≤ (4 * g + 2) ^ 2 →
      O.valuation ((D'.f i).coeff ((w : ℤ) - i)) < 1 := fun i hi w hw hw' =>
    hdisc (i, (w : ℤ)) (Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hi,
      Finset.mem_Icc.mpr ⟨by show (1 : ℤ) ≤ w; exact_mod_cast hw,
        by show (w : ℤ) ≤ ((4 * g + 2) ^ 2 : ℕ); exact_mod_cast hw'⟩⟩)
  let Ψ : L⸨X⸩ →ₐ[L] L⸨X⸩ := Φ.symm
  let F : ℕ → MvPolynomial (Fin 2) L := fun j =>
    if h : 2 * g ≤ j then Classical.choose (GenerateRelationTheory.monicEqZero cells D' hg hD' Ψ j h) else 0
  have hFspec : ∀ j (h : 2 * g ≤ j), MvPolynomialAevalCondition_4 j (j + 1) (D'.f j) (D'.f (j + 1)) (F j) ∧
      MvPolynomialAevalCondition_4 j (j + 1) (Φ.symm (D'.f j)) (Φ.symm (D'.f (j + 1))) (F j) := by
    intro j h
    have := Classical.choose_spec (GenerateRelationTheory.monicEqZero cells D' hg hD' Ψ j h)
    simp only [F, h, ↓reduceDIte]
    exact this
  refine ⟨F, fun j hj => ?_, fun j hj => ?_⟩
  · have := GenerateRelationTheory.coeffConditionMemSubtype cells O D D' Φ hD' hiso j hj.1
    exact ⟨this.2.2.1, this.2.2.2⟩
  · obtain ⟨h1, h2⟩ := hFspec j hj.1
    obtain ⟨hjaImpl, hjb⟩ := hj
    have hj1 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨hjaImpl, by omega⟩
    have hj2 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    have hab : j * (j + 1) ≤ (4 * g + 2) ^ 2 := by nlinarith
    have hsmImpl := ToMonoidWithZeroHomCoeffSingleSameTheory.valuationLtOne_71 cells.rootIff.genusInProof_2 cells.rootIff.relation O j (j + 1)
      (D'.f j) (D'.f (j + 1)) (F j) (by omega) (by omega) (by simp)
      (GenerateRelationTheory.coeffConditionMemSubtype cells O D D' Φ hD' hiso j hjaImpl).1
      (GenerateRelationTheory.coeffConditionMemSubtype cells O D D' Φ hD' hiso (j + 1) (by omega)).1
      (GenerateRelationTheory.coeffMemO_4 cells O D' hg hs hD' hN hdisc j hj1)
      (GenerateRelationTheory.coeffMemO_4 cells O D' hg hs hD' hN hdisc (j + 1) hj2)
      (fun w hw hw' => hModularFormIdentity j hj1 w hw (hw'.trans hab))
      (fun w hw hw' => hModularFormIdentity (j + 1) hj2 w hw (hw'.trans hab)) h1
    exact ⟨h2, hsmImpl.1, hsmImpl.2⟩

theorem isIntegralNeZeroMap : FilterConditionFreeRingCondition_2 := by
  intro cells maximalInProof algebraicIndependentIdentity L _ O g D D' Φ hg hs hD hD' hN hiso hdisc
  obtain ⟨F, hY, hF⟩ := valuationLtOne_197 cells O D D' Φ hg hs hD' hN hiso hdisc
  have hIccMembership_3 := HxvalCoeffSingleSameTheory.coeffMemO_5 O D (fun j => Φ.symm (D'.f j)) F cells maximalInProof algebraicIndependentIdentity hg hs hD hY hF
  obtain ⟨Z, hZImpl, hrel⟩ := SupportCompEqIsPWOSupportTheory.rangeIdentity_32 O cells D hD (fun j => Φ.symm (D'.f j)) hY hIccMembership_3 F hF
  exact MulEqRightEqOrLtOfLeTheory.coeffConditionGePow _ (SupportCompEqIsPWOSupportTheory.primesEquivNeZero O hs) Z hZImpl hrel

end Arithmetic.MilnorWood.GenusImpl.CellHeightBounds
