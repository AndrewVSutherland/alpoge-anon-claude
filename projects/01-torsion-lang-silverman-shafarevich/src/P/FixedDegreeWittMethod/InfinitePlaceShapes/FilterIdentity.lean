import P.FixedDegreeWittMethod.InfinitePlaceShapes.ArithmeticFixedDegreeCondition2
import P.FixedDegreeWittMethod.InfinitePlaceShapes.KindHbase

namespace Arithmetic.FixedDegree
open Fintype (card)

namespace CardShiftConditionCondition

private def cardIffValuationIdentity {s r W : ℕ} (c : KindCardBoolTheory.EquivPermCarrier s r W) :
    Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r) :=
  fun j => (c.2.2.2.2 j).trans finSumFinEquiv.symm

private theorem filterIdentity_2 {s r W : ℕ} (κ : DepTauCardDepData (Fin s ⊕ Fin r)) (hκ : κ.ShiftCondition W)
    (τ : Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) :
    ∃ c : KindCardBoolTheory.EquivPermCarrier s r W, c.cNePolynomial = κ ∧ cardIffValuationIdentity c = τ := by
  obtain ⟨hb, h0, h1⟩ := hκ
  have hlt : ∀ l, (κ.e l + W).toNat < 2 * W + 1 := fun l => by
    have := hb l
    omega
  refine ⟨(κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
    fun j => (τ j).trans finSumFinEquiv), ?_, ?_⟩
  · have hexpImpl : KindCardBoolTheory.EquivPermCarrier.kindInProof
        ((κ.kind, κ.real, fun l => ⟨(κ.e l + W).toNat, hlt l⟩, κ.i₀,
          fun j => (τ j).trans finSumFinEquiv) : KindCardBoolTheory.EquivPermCarrier s r W) = κ.e := by
      funext l
      simp only [KindCardBoolTheory.EquivPermCarrier.kindInProof]
      split_ifs with hk
      · rw [h0 hk]
        rfl
      · have := hb l
        show (((κ.e l + W).toNat : ℕ) : ℤ) - W = κ.e l
        omega
    obtain ⟨k, b, e, i⟩ := κ
    simp only [KindCardBoolTheory.EquivPermCarrier.cNePolynomial, KindCardBoolTheory.EquivPermCarrier.kind, hexpImpl]
    congr 1
    simp only at h1 ⊢
    split_ifs with h
    · exact absurd h.2 (h1 h.1)
    · rfl
  · funext j
    ext x
    simp [cardIffValuationIdentity]

end CardShiftConditionCondition

theorem filterIdentity_11 : CardShiftConditionCondition := by
  intro s r K W hs hK hW
  refine ⟨KindCardBoolTheory.EquivPermCarrier s r W, inferInstance, KindCardBoolTheory.EquivPermCarrier.cNePolynomial,
    CardShiftConditionCondition.cardIffValuationIdentity, KindCardBoolTheory.cardLePow_30 hs hK hW,
    KindCardBoolTheory.EquivPermCarrier.isLtKind, fun κ hκ τ => ?_⟩
  obtain ⟨c, hc, hτ⟩ := CardShiftConditionCondition.filterIdentity_2 κ hκ τ
  exact ⟨c, hc, hτ⟩

end Arithmetic.FixedDegree
