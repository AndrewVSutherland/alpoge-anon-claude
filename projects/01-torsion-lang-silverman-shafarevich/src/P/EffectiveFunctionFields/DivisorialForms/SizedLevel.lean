module
public import P.EffectiveFunctionFields.DivisorialForms.AevalIdentity
public import P.EffectiveFunctionFields.DivisorialForms.IterateIterateSuccApply

@[expose] public section

noncomputable section
namespace Arithmetic.AbelianHeights.SizedThetaPresentations
open MvPolynomial Arithmetic.V.EffectiveForm Arithmetic.EffectiveAlgebra Arithmetic.CharZeroOpensCondition Fintype
open scoped Nat

variable {g M : ℕ}
private theorem boundedDegree_8 {σ : Type} {s t : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded s P) (hst : s ≤ t) : Bounded t P :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

theorem LevelSizedElimConeData.mono {P : GenRootAlgebraMapWeightedData g M} {s t : ℕ} (h : LevelSizedElimConeData P s) (hst : s ≤ t) :
    LevelSizedElimConeData P t := by
  refine ⟨h.level.trans hst, ?_, fun y => (h.weight y).trans hst, fun y => ?_, ?_⟩
  · obtain ⟨τ, hτ, y, hy, h1, h2, h3⟩ := h.sized
    exact ⟨τ, hτ, y, hy, h1.trans hst, h2.trans hst, fun l =>
      (h3 l).imp fun H hH => ⟨hH.1, boundedDegree_8 hH.2.1 hst, hH.2.2⟩⟩
  · obtain ⟨q, hq, hb, hm⟩ := h.integral y
    exact ⟨q, hq, ⟨hb.1.trans hst, fun k => boundedDegree_8 (hb.2 k) hst⟩, hm⟩
  · obtain ⟨n, hn, hns, h1, h2⟩ := h.formsImpl
    exact ⟨n, hn, hns.trans hst, h1, h2⟩

theorem hgoodMono : LiftPairCondition := by
  intro hF G G' hL hT g M s hgood hs hw
  obtain ⟨P, hP⟩ := aevalIdentity_60 hL.1 hT hF hgood hs hw
  exact ⟨P, hP.mono (hL.le le_rfl (by norm_num))⟩

end Arithmetic.AbelianHeights.SizedThetaPresentations
