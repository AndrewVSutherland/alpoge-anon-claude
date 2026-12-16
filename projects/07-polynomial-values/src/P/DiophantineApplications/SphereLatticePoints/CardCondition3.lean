module
public import P.DiophantineApplications.SphereLatticePoints.LiftCondition2

@[expose] public section

noncomputable section
namespace Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory

namespace CardCondition_46

theorem cardBound_283 {U : ℕ → ℕ} (hU : PolynomialCorollariesCondition U) {n : ℕ} {K : Type} [Field K] [Algebra ℚ K]
    {P : Polynomial (Polynomial ℚ)} {t y : K} (hK : Corollaries.Curves.IsCurveFunctionField ℚ K)
    (hg : 2 ≤ Corollaries.Curves.functionFieldGenus ℚ K) (hM : Corollaries.Curves.IsModel P t y) (hD : Corollaries.Curves.DegreeLe P n)
    (hP : P.IsPrimitive) (Z : Finset (ℚ × ℚ)) (hZImpl : ∀ p ∈ Z, P.evalEval p.1 p.2 = 0) : Z.card ≤ U n := by
  have hsub : (↑Z : Set (ℚ × ℚ)) ⊆ {p : ℚ × ℚ | P.evalEval p.1 p.2 = 0} := fun p hp => hZImpl p hp
  have h := (Set.encard_le_encard hsub).trans (hU n K P t y hK hg hM hD hP)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact_mod_cast h

end CardCondition_46

theorem cardCondition_35 : CardCondition_46 := by
  intro U m N S hU hS
  obtain ⟨K, _, _, P, t, y, φ, hK, hg, hM, hD, hP, hzeroImpl, hSLeUniv⟩ := hS
  have himage : (S.image φ).card ≤ U N :=
    CardCondition_46.cardBound_283 hU hK hg hM hD hP (S.image φ) (by
      intro p hp
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
      exact hzeroImpl x hx)
  calc S.card ≤ N * (S.image φ).card := Finset.card_le_mul_card_image (f := φ) S N (fun w _ => hSLeUniv w)
    _ ≤ N * U N := Nat.mul_le_mul_left N himage

end Arithmetic.IntegerPointCounting.CardLeMulCardImageIsPrimitiveTheory
