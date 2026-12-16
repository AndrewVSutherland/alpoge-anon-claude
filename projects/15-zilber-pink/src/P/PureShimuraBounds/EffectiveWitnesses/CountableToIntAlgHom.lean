import P.PureShimuraBounds.ZariskiClosureBounds.MkLeftInjectiveMapUnitsInv
set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.EffectiveWitnesses.EvalMonomialProdPUnitTheory
open MvPolynomial PureShimura PureShimura.PadicFrobenius PureShimura.PowerSeriesExpansions AckLeAckLtAckRightTheory NumberField

variable {σ τ : Type} [Fintype σ] [Fintype τ] {R R' : ℕ}
theorem subgroupCompAevalApply (analyticAtEqDet : K.ContainsSpecialLinearElimCard) {B : Type} [CommRing B] {f : σ → B} {υ : τ → B} (b : ContainsSpecialLinearImpl R) (r : Fintype.card σ ≤ R) (z : C.MatrixRootCondition R υ)
    (e : ∀ l, C.AnalyticOnNhdBallMapsToKroneckerData R υ (f l)) (x : B →+* ℂ) (singleMembership : {y : B →+* ℂ | y ∘ f = x ∘ f}.Finite) : SubmoduleMatrixCondition ℂ (A 2 R) (x ∘ f) (x ∘ υ) := by
  choose P p1 p2 using e
  have k : ∀ x : B →+* ℂ, subgroupInProof_4 P (x ∘ f) (x ∘ υ) := fun x => funext fun l =>
    ((congrArg x (p2 l)).trans (comp_aeval_apply υ x.toIntAlgHom (P l)) : x (f l) = aeval (x ∘ υ) (P l))
  have u : ∀ {a a' b}, subgroupInProof_4 P a b → subgroupInProof_4 P a' b → a = a' := fun h h' => Eq.trans h (Eq.symm h')
  have c : {b : τ → ℂ | (∃ x : B →+* ℂ, b = x ∘ υ) ∧ subgroupInProof_4 P (x ∘ f) b}.Countable := ((singleMembership.image fun y : B →+* ℂ => y ∘ υ).subset
    fun b h => h.1.elim fun y e => ⟨y, u (e ▸ k y) h.2, e.symm⟩).countable
  exact ((analyticAtEqDet (σ → ℂ) (τ → ℂ) R b (rBound_22 r) (rBound_22 z.1) _ (constPrimrec b z.2.2 p1) () (x ∘ f) (x ∘ υ) ⟨⟨x, rfl⟩, k x⟩).2 c).1

theorem pts (analyticAtEqDet : K.ContainsSpecialLinearElimCard) : FamIsAlgClosedCondition := fun _ _ _ _ _ g R _ b r _ _ _ z e x => 
  impMatrix_2 (R := A 2 R) (R' := A 4 R) (subgroupCompAevalApply analyticAtEqDet b ((Fintype.card_fin _).trans_le r) z e x (ringHomBound g _)) (AckLeAckLtAckRightTheory.monotoneInProof_5 (k := 2) (l := 4) (by omega) R)
end PureShimuraBounds.EffectiveWitnesses.EvalMonomialProdPUnitTheory
