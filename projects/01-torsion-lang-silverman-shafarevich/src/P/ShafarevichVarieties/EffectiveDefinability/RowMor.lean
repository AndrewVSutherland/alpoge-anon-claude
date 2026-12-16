import P.ShafarevichVarieties.EffectiveDefinability.SubmonoidCondition
import P.ShafarevichVarieties.EffectiveDefinability.MorNotForallNot

set_option autoImplicit false
noncomputable section
namespace EffectiveDefinability.SuccIterateAevalZeroTheory
open MvPolynomial ErgodicHeights.A EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory
section
variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ Θ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {n : Γ.α → ℕ} {σ : Δ.α → Γ.α}
include K
theorem comapIffValuation_2 (s : EncPrimrecCondition Γ Δ σ) {τ : Θ.α → Δ.α} (t : EncPrimrecCondition Δ Θ τ) : EncPrimrecCondition Γ Θ fun b => σ (τ b) := matrixInProof_8 K s t
theorem idealValuationSubring (s : EncPrimrecCondition Γ Δ σ) {v : ∀ b, ι (σ b)} (h : Dt Δ v) : EncPrimrecCondition (Γ.ixImpl ι) Δ fun b => ⟨σ b, v b⟩ := ((K.mor Γ ι).2.2.2.2.2 Δ σ s).2.1 v h
theorem derivationGt (t : PrimrecPrimrecRelCondition Γ ι) (h : PrimrecPredEncCondition Γ n) : PrimrecPrimrecRelCondition Γ fun a => Fin (n a) → Option (ι a) := ((K.mulEqPow_2 Γ _ ι n).2.2.1 ((K.mulEqPow_2 Γ ι ι n).2.2.1 t).1).2.1 h
theorem row {x : ∀ a, κ a × ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition (Γ.ixImpl κ) fun z i => x z.1 (z.2, i) := by
  have s := sigmaInProof_2 K (Γ.ixImpl κ) fun z => ι z.1
  exact (pAImpl K (comapIffValuation_2 K (sigmaInProof_2 K Γ κ) s) h (v := fun b => (b.1.2, b.2)) (derivationSubmodule K (sumInProof K s (morMatrixGt K Γ κ)) (morMatrixGt K (Γ.ixImpl κ) fun z => ι z.1) :) :)
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ)
include t t'
theorem evalGt {P : ∀ a, κ a → valuationSubringInProof (ι a)} (p : TotalDegreeMatrixCondition (Γ.ixImpl κ) fun z => P z.1 z.2) : mvPolynomialInProof_2 Γ fun a => {x | ∀ i, eval x (P a i) = 0} := by
  have s := sigmaInProof K Γ ι
  have s' := sigmaInProof_2 K (Γ.comapIffValuation_3 ι) fun z => κ z.1
  have q := pPImpl K (idealValuationSubring K (comapIffValuation_2 K s s') (morMatrixGt K (Γ.comapIffValuation_3 ι) fun z => κ z.1)) p
  have x := pV K s' (valueEqZero_36 K Γ ι)
  have y := pYImpl K (comapIffValuation_2 K s s') t
  have z := eq K (aevalEqEval K y q x) (tendstoAtTop K _)
  exact (natGt K (pYImpl K s t') z :)
theorem mvPolynomialMemR (hn : PrimrecPredEncCondition Γ n) (Φ : ∀ a, (κ a → valuationSubringInProof (ι a)) → Prop)
    (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ P : ∀ b, κ (σ b) → valuationSubringInProof (ι (σ b)), (TotalDegreeMatrixCondition (Δ.ixImpl fun b => κ (σ b)) fun z => P z.1 z.2) → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (P b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ P : κ a → valuationSubringInProof (ι a), (∀ k, (P k).totalDegree ≤ n a) ∧ Φ a P := by
  have w := ((K.mNePolynomial Γ ι t).1 n hn).1
  have s := sigmaInProof K Γ fun a => κ a × (Fin (n a) → Option (ι a))
  have s' := comapIffValuation_2 K s (sigmaInProof_2 K (Γ.comapIffValuation_3 fun a => κ a × (Fin (n a) → Option (ι a))) fun z => κ z.1)
  have x := row K (κ := fun z => κ z.1) (ι := fun z => Fin (n z.1) → Option (ι z.1)) (Γ := Γ.comapIffValuation_3 fun a => κ a × (Fin (n a) → Option (ι a))) (valueEqZero_36 K Γ _)
  have q := ((K.mNePolynomial _ _ (pYImpl K s' t)).1 _ (sumInProof K s' hn)).2.1 _ x
  have r := h _ _ s (fun z k => mvPolynomialInProof_42 fun u => z.2 (k, u)) q
  refine continuousAtGt (normIdentity_5 K (submoduleZMod_12 K t' (derivationGt K t hn)) r) fun a => ⟨fun ⟨P, d, e⟩ => ?_, fun ⟨c, e⟩ => ⟨_, fun k => (w a _).2 ⟨_, rfl⟩, e⟩⟩
  choose c hc using fun k => (w a (P k)).1 (d k)
  exact ⟨fun q => c q.1 q.2, (congrArg (Φ a) (_root_.funext hc)).mp e⟩
end

theorem exceptionalInProof_3 : mvPolynomialDistBound.SubalgebraEndCondition_3 := by
  intro K Γ ι _ _ t n hn
  refine ⟨fun Φ h => (K.bdd Γ ι t n hn).1 Φ (h _ _ (sigmaInProof_2 K Γ fun _ => ℕ) _ (morMatrixGt K Γ fun _ => ℕ)), fun κ _ _ Φ t' => mvPolynomialMemR K t t' hn Φ, fun U Φ u h => ?_⟩
  exact continuousAtGt (mvPolynomialMemR K t (fractionRingSubring K hn) hn (fun a A => Φ a {x ∈ U a | ∀ i, eval x (A i) = 0}) fun Δ σ s P p =>
    h Δ σ s (fun b => {x ∈ U (σ b) | ∀ i, eval x (P b i) = 0}) (analyticAtGtPolynomial K (pS K s u) (evalGt K (pYImpl K s t) (pYImpl K s (fractionRingSubring K hn)) (P := P) p) :)) fun a => ⟨fun ⟨_, ⟨A, d, e⟩, f⟩ => ⟨A, d, e ▸ f⟩, fun ⟨A, d, f⟩ => ⟨_, ⟨A, d, rfl⟩, f⟩⟩
end EffectiveDefinability.SuccIterateAevalZeroTheory
