import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveFormImpl
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory naturalInProof_43
namespace MatrixIntermediateFieldCondition_4
variable (K : SchemeBranchSmoothCurveIntegralData) (V : MatrixValCondition) {Γ : EncArrTopEncData} {J κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, Fintype (J a)] [∀ a, subalgebraEnd_2 (κ a)]
  {b c N : Γ.α → ℕ} {Y : ∀ a, J a → ℂ} {z Q : ∀ a, Fin (c a) → ℂ}
include K

theorem selImpl {h : ∀ a, Fin (c a) → κ a → ℂ} {k : ∀ a, Fin (c a) → κ a}
    (hh : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × κ a) => h a q.1 q.2) (hk : Dt Γ k) : MatrixMvPolynomialCondition Γ fun a j => h a j (k a j) :=
  derivationSubmoduleSum K fun _ _ m _ hj => (pAImpl K m hh (derivationSubmodule K hj (derivationInProof_11 K (sumInProof K m hk :) hj :) :) :)

include V
theorem valEqSum (t : PrimrecPrimrecRelCondition Γ J) (hb : PrimrecPredEncCondition Γ b) (hc : PrimrecPredEncCondition Γ c) (hN : PrimrecPredEncCondition Γ N) (hY : MatrixMvPolynomialCondition Γ Y) (hz : MatrixMvPolynomialCondition Γ z) (hQ : MatrixMvPolynomialCondition Γ Q) :
    MatrixPderivGtNotAndCases Γ fun a => (∀ j, Val (b a) (Y a) (Q a j)) ∧ (N a : ℂ) = ∑ j, z a j * Q a j := by
  have s1 := algebraicIndependentElim K (fractionRingSubring K hc) (Φ := fun a j => Val (b a) (Y a) (Q a j)) fun Δ σ m j hj =>
    (V Δ (fun e => J (σ e)) (pYImpl K m t) (fun e => b (σ e)) (fun e => Y (σ e)) (fun e => Q (σ e) (j e)) (oneLtValuation K m hb)
      (pV K m hY :) (pAImpl K m hQ hj :)).1
  have s2 := eq K (matrixInProof_26 K hN) (smImpl K (fractionRingSubring K hc) (evalGtIdentity K hz hQ))
  exact analyticAtGtPolynomial K s1 s2

theorem valEqSum_2 (t : PrimrecPrimrecRelCondition Γ J) (hb : PrimrecPredEncCondition Γ b) (hc : PrimrecPredEncCondition Γ c) (hY : MatrixMvPolynomialCondition Γ Y) (hz : MatrixMvPolynomialCondition Γ z) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j :=
  bddSigmaLe K hb (Φ := fun a N => 0 < N ∧ ∃ Q : Fin (c a) → ℂ, (∀ j, Val (b a) (Y a) (Q j)) ∧ (N : ℂ) = ∑ j, z a j * Q j)
    fun _ σ m N hN => analyticAtGtPolynomial K (normLeHouse K (coeffEqSupport 1) hN :) (nodeInProof K (fractionRingSubring K (oneLtValuation K m hc))
      (Φ := fun e Q => (∀ j, Val (b (σ e)) (Y (σ e)) (Q j)) ∧ (N e : ℂ) = ∑ j, z (σ e) j * Q j) fun _ _ m' _ hQ =>
        (valEqSum K V (pYImpl K (renameEqCoeff K m m') t :) (oneLtValuation K (renameEqCoeff K m m') hb) (oneLtValuation K (renameEqCoeff K m m') hc) (oneLtValuation K m' hN) (pV K (renameEqCoeff K m m') hY :)
          (pV K (renameEqCoeff K m m') hz :) hQ :))
end MatrixIntermediateFieldCondition_4

theorem hhValMap : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixValCondition → SubalgebraEndCondition_4 := by
  intro K _ V Γ ι _ _ t κ _ _ b c y h h' u hb hc hy hh hh'
  refine algebraicIndependentElim K (derivationGt K u hc) (Φ := fun a k => ∃ N ≤ b a, 0 < N ∧ ∃ Q : Fin (c a) → ℂ,
    (∀ j, Val (b a) (Sum.elim (y a) (Sum.elim (fun j => h a j (k j)) fun j => h' a j (k j))) (Q j)) ∧
      (N : ℂ) = ∑ j, h a j (k j) * Q j) fun Δ σ m k hk => ?_
  have f := fractionRingSubring K (oneLtValuation K m hc)
  have z := MatrixIntermediateFieldCondition_4.selImpl K (h := fun e => h (σ e)) (pV K m hh :) hk
  have z' := MatrixIntermediateFieldCondition_4.selImpl K (h := fun e => h' (σ e)) (pV K m hh' :) hk
  have s := MatrixIntermediateFieldCondition_4.valEqSum_2 K V (derivationGtGt_2 K (pYImpl K m t) (derivationGtGt_2 K f f)) (oneLtValuation K m hb) (oneLtValuation K m hc)
    (elimGt K (pYImpl K m t) (pV K m hy :) (elimGt K f z z')) z
  exact s

end SmoothHypersurfaces.EffectiveFormImpl
