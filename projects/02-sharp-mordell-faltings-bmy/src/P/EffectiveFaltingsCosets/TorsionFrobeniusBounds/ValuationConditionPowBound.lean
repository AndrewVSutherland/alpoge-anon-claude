module
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.AlgebraicIndependentIff
public import P.EffectiveFaltingsCosets.TorsionFrobeniusBounds.ExistsPointAevalCondition
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.DerivationEqAlgebraMap
public import P.EffectiveFaltingsCosets.GenericPointSpecialisation.SupportMatrixIdentity
public import P.EffectiveFaltingsCosets.GeneratedCotangentCharts.ModelConditionNorm

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic.V.EffectiveForm

namespace GConditionCondition_3

theorem algOfSizeGtAlgebraMap {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : AlgOfSize m u x) : AlgOfSize m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem powBoundInProof_1730 {G G' : ℕ → ℕ} (h : ClosedConditionDimCondition 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.powLeSize le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.powLeSize (by have := hG.addLeMax 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, jump] using h.2 g

end GConditionCondition_3

open GConditionCondition_3 in
theorem valuationConditionPowBound : GConditionCondition_3 := by
  intro hsub halImpl G G' hJImpl hT hspecInProof S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : ValuationCondition G := hJImpl.1
  have hL : SizeCalculus.ModelCondition G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := powBoundInProof_1730 hJImpl g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.powLeSize hij le_rfl
  obtain ⟨Q, η, hη, hQ, hSupportMembership_2, hspec⟩ := UltrafilterTendstoTendstoCharZero.CharZeroPointLamGData.existsPointAevalCondition S hG hspecInProof Γ
  obtain ⟨t, ht⟩ := UltrafilterTendstoTendstoCharZero.CharZeroPointLamGData.derivationEqAlgebraMap S Γ
  obtain ⟨H, hH, hdropHyp⟩ := UltrafilterTendstoTendstoCharZero.CharZeroPointLamGData.supportMatrixIdentity_3 S hsub halImpl Γ t ht hη hQ hspec
  have hvImpl : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.bLePow 2 _)
  have hAlgOfSizeGt : ∀ l, AlgOfSize (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.pointGtHIdentityGt S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have hAlgOfSizeGt_3 : ∀ l, AlgOfSize (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => algOfSizeGtAlgebraMap _ (hSupportMembership_2 l)
  obtain ⟨o', z, hz, hOneIdentity_20, hzs⟩ :=
    S.existsAevalConditionAlgOfSize_4 hL.mvPolynomialDistinct hgm hS hvImpl Γ.hasImpl hQs hAlgOfSizeGt hAlgOfSizeGt_3
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.bLePow 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', hHP_13, hHP_18⟩ := S.algebraicIndependentGtAlgOfSize hL.dependent hG hvImpl hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (hSupportMembership_2 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, hdropHyp, hz, hOneIdentity_20, (S.algebraicIndependentIff _).2 hHP_13, fun l => (hHP_18 l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end Corollaries.LogCotangent
