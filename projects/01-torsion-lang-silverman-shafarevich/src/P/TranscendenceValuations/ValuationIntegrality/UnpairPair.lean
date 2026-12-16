import P.TranscendenceValuations.ValuationIntegrality.OverValuation
import P.TranscendenceValuations.ComputableDegreeBounds.AevalIdentitySubmoduleSystem

set_option autoImplicit false
namespace UniformPoints.InvLeOneAdjoinSpanTheory
open EffectiveDefinability.subalgebraInProof_5
open SmoothHypersurfaces.EffectiveFormImpl.hMap_32 (notBallCountable pm)
open NatPairUnusedSectionVarsTheory (finiteDimensionalNeIsIntegral unpairEqX arrGt_3)
def SubmoduleSpanCondition_3 (n s : ℕ) (t : ℕ → ℂ) (b : ℕ) : Prop := Irreducible (mvPolynomialInProof_42 (finiteDimensionalNeIsIntegral 0 t (Fin s → Option (Fin (n + 1))))) → ValuationSubringOverCondition b (mvPolynomialInProof_42 (finiteDimensionalNeIsIntegral 0 t (Fin s → Option (Fin (n + 1)))))
def unpairPair (c : ℕ) : (ℕ → ℂ) → ℕ → Prop := SubmoduleSpanCondition_3 c.unpair.1 c.unpair.2
theorem unpairPairIdentity (n s : ℕ) : unpairPair (n.pair s) = SubmoduleSpanCondition_3 n s := by simp only [unpairPair, Nat.unpair_pair]
theorem xEqZero (K : SchemeBranchSmoothCurveIntegralData) {Γ : EncArrTopEncData} {n : Γ.α → ℕ} (h : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) := (K.mulEqPow_2 Γ (fun _ => Unit) (fun _ => Unit) n).2.1 h
theorem unpairPairGt_3 (K : SchemeBranchSmoothCurveIntegralData) (coeffIffRange : MvPolynomialIrreducibleCondition_2) (Γ : EncArrTopEncData) {c b : Γ.α → ℕ} (hc : PrimrecPredEncCondition Γ c) (hb : PrimrecPredEncCondition Γ b) : MatrixPderivGtNotAndCases Γ fun a => unpairPair (c a) (Γ.arr a) (b a) := by
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have primrecGtUnpair : Primrec fun e : ℕ => e.unpair.2 := Primrec.snd.comp Primrec.unpair
  have n : PrimrecPredEncCondition Γ fun a => (c a).unpair.1 := notBallCountable u1 hc
  have s : PrimrecPredEncCondition Γ fun a => (c a).unpair.2 := notBallCountable primrecGtUnpair hc
  have n1 : PrimrecPredEncCondition Γ fun a => (c a).unpair.1 + 1 := notBallCountable (g := fun e => e + 1) Primrec.succ n
  have p := ((K.mNePolynomial Γ _ (xEqZero K n1)).1 _ s).2.1 _ (arrGt_3 K Γ 0 _)
  have a := coeffIffRange Γ b _ _ hb n p
  exact a
theorem submoduleIdentity_27 (log : EffectiveDefinability.subalgebraInProof_5.EncArrCondition) (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) (pairUnpair : EffectiveDefinability.subalgebraInProof_5.PrimrecTopCondition) : UniformPoints.IdealSpanCondition_12 := by
  intro rc coeffIffRange
  obtain ⟨L⟩ := log
  have u1 : Primrec fun e : ℕ => e.unpair.1 := Primrec.fst.comp Primrec.unpair
  have k : PrimrecPredEncCondition (((top L).ixImpl fun _ => ℕ).ixImpl fun _ => ℕ) fun w => w.1.1.1 := ⟨fun e => e.unpair.1.unpair.1, u1.comp u1, fun w => by simp only [Nat.unpair_pair]; rfl⟩
  have f := unpairPairGt_3 evalEqPow coeffIffRange _ k (evalEqPow.mor ((top L).ixImpl fun _ => ℕ) fun _ => ℕ).2.2.2.1
  have g := (evalEqPow.bdd ((top L).ixImpl fun _ => ℕ) (fun _ => Unit) (evalEqPow.mulEqPow_2 _ (fun _ => Unit) (fun _ => Unit) 0).1 (fun z => z.2) (evalEqPow.mor (top L) fun _ => ℕ).2.2.2.1).1
    (fun z b => unpairPair z.1.1 z.1.2 b) f
  have co : ∀ n s t, ∃ b, SubmoduleSpanCondition_3 n s t b := fun n s t => by
    by_contra z
    exact z ⟨0, fun h => (z ((rc n _ h).imp fun _ q _ => q)).elim⟩
  obtain ⟨G, c, h⟩ := pairUnpair L (fun a M => ∃ b ≤ M, unpairPair a.1 a.2 b) (fun e => e.pair e) (Primrec₂.natPair.comp Primrec.id Primrec.id) g
    fun a => ⟨fun _ _ l ⟨b, x, y⟩ => ⟨b, x.trans l, y⟩, (co _ _ a.2).imp fun b q => ⟨b, le_rfl, q⟩⟩
  refine ⟨G, c, fun s n l P d i => ?_⟩
  have cs : ∀ m : ℕ, PrimrecPredEncCondition (top L) fun _ => m := fun m => ⟨fun _ => m, Primrec.const m, fun _ => rfl⟩
  obtain ⟨x, rfl⟩ := (((evalEqPow.mNePolynomial (top L) _ (xEqZero evalEqPow (cs (n + 1)))).1 _ (cs s)).1 (0, 0) P).1 d
  obtain ⟨W, finsuppStrictBound⟩ : ∃ W : ℕ → ℕ → ℂ, W 0 = Function.extend subalgebraEnd_2.cd x 0 := ⟨fun _ => _, rfl⟩
  obtain ⟨b, lb, q⟩ := h s (n.pair s, fun n => W n.unpair.1 n.unpair.2) (pm l le_rfl)
  have q' : unpairPair (n.pair s) (fun n => W n.unpair.1 n.unpair.2) b := q
  rw [unpairPairIdentity, SubmoduleSpanCondition_3, unpairEqX W 0 x finsuppStrictBound] at q'
  exact ⟨b, lb, q' i⟩
end UniformPoints.InvLeOneAdjoinSpanTheory
