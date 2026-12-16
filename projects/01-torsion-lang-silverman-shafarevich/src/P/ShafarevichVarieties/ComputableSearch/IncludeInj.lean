import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum
import P.ShafarevichVarieties.ComputableSearch.BoundedDegree

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.hFib
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces SmoothHypersurfaces.EffectiveFormImpl SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ : EncArrTopEncData} {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] {m p k q c : Γ.α → ℕ} {F G : Γ.α → ℂ}
include K

theorem matrixGt_31 {P : Γ.α → Prop} (d : DecidablePred P) (h : MatrixPderivGtNotAndCases Γ P) (hF : matrixInProof_24 Γ F) (hG : matrixInProof_24 Γ G) :
    matrixInProof_24 Γ fun a => @ite _ (P a) (d a) (F a) (G a) := (K.matrixGtCoeff.1 Γ F G hF hG).2.2.2.2.2 P h

section
variable [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι)
include t
theorem xiImpl {Φ : ∀ a, ι a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (i b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ i, Φ a i :=
  intermediateFieldEqTrdeg K t (P := fun z => Φ z.1 z.2) (h _ _ (sigmaInProof_2 K Γ ι) _ (morMatrixGt K Γ ι))
theorem uniformPoints_3 {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => x (σ b) (i b)) :
    matrixInProof_24 Γ fun a => ∑ i, x a i := (K.matrixGtCoeff.2.2.2 Γ ι t x (derivationSubmoduleSum K h)).1
theorem mulEqSum {x : ∀ a, ι a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, ι (σ b), Dt Δ i → matrixInProof_24 Δ fun b => x (σ b) (i b)) :
    matrixInProof_24 Γ fun a => ∏ i, x a i := (K.matrixGtCoeff.2.2.2 Γ ι t x (derivationSubmoduleSum K h)).2.1
theorem evalIff_4 {x : ∀ a, ι a → ℂ} (h : MatrixMvPolynomialCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => x a = 0 := comapIffValuation_10 K t (y := fun _ _ => 0) h (tendstoAtTop K _)
end

theorem matrixGtSingleIdentity {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {w : ∀ a, Fin (m a) → Fin (p a) → ℂ} (hm : PrimrecPredEncCondition Γ m) (hp : PrimrecPredEncCondition Γ p) (hπ : MatrixMvPolynomialCondition Γ π)
    (hw : MatrixMvPolynomialCondition Γ fun a (r : Fin (m a) × Fin (p a)) => w a r.1 r.2) : matrixInProof_24 Γ fun a => singleIdentity_2 (π a) (w a) :=
  uniformPoints_3 K (derivationGt K (fractionRingSubring K hp) hm) (x := fun a I => π a I * ∏ i, w a i (I i)) fun _ σ s I hI =>
    evalGtIdentity K (pAImpl K s hπ hI :) (mulEqSum K (fractionRingSubring K (oneLtValuation K s hm)) (x := fun e i => w (σ e) i (I e i)) fun _ _ s' _ hi =>
      (pAImpl K (renameEqCoeff K s s') hw (derivationSubmodule K hi (derivationInProof_11 K (sumInProof K s' hI :) hi)) :))

theorem inj {f : ∀ a, Fin (p a) → Fin (k a)} (hp : PrimrecPredEncCondition Γ p) (hf : Dt Γ f) : MatrixPderivGtNotAndCases Γ fun a => (f a).Injective :=
  algebraicIndependentElim K (fractionRingSubring K hp) (Φ := fun a i => ∀ j, f a i = f a j → i = j) fun _ σ s i hi =>
    algebraicIndependentElim K (fractionRingSubring K (oneLtValuation K s hp)) (Φ := fun e j => f (σ e) (i e) = f (σ e) j → i e = j) fun _ _ s' _ hj =>
      integrableGtNorm K (contDiffAtInProof K (derivationInProof_11 K (sumInProof K (renameEqCoeff K s s') hf :) (sumInProof K s' hi :)) (derivationInProof_11 K (sumInProof K (renameEqCoeff K s s') hf :) hj)) (contDiffAtInProof K (sumInProof K s' hi :) hj)

theorem aevalIdentity_5 {f : ∀ a, Fin (p a) → Fin (k a)} {ξ : ∀ a, Fin (k a) → ℂ} (hf : Dt Γ f) (hξ : MatrixMvPolynomialCondition Γ ξ) : MatrixMvPolynomialCondition Γ fun a => ξ a ∘ f a :=
  derivationSubmoduleSum K fun _ _ s _ hi => (pAImpl K s hξ (derivationInProof_11 K (sumInProof K s hf :) hi) :)

theorem vEqZero {τ : ∀ a, Fin (p a) → ℂ} {π : ∀ a, (Fin (m a) → Fin (p a)) → ℂ} {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hm : PrimrecPredEncCondition Γ m)
    (hp : PrimrecPredEncCondition Γ p) (hτ : MatrixMvPolynomialCondition Γ τ) (hπ : MatrixMvPolynomialCondition Γ π) (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    MatrixMvPolynomialCondition Γ fun a (u : Option (Fin (p a)) × (Fin (m a) → Fin (q a))) => u.1.elim 1 (τ a) * singleIdentity_2 (π a) (t a ∘ u.2) :=
  derivationSubmoduleSum K fun _ σ s u hu => evalGtIdentity K (pAImpl K s (elimGt_24 K (fractionRingSubring K hp) hτ) (derivationMatrixGt K hu).1 :)
    (matrixGtSingleIdentity K (w := fun e => t (σ e) ∘ (u e).2) (oneLtValuation K s hm) (oneLtValuation K s hp) (pV K s hπ :) (derivationSubmoduleSum K fun _ _ s' _ hr =>
      (pAImpl K (renameEqCoeff K s s') ht (derivationSubmodule K (derivationInProof_11 K (sumInProof K s' (derivationMatrixGt K hu).2 :) (derivationMatrixGt K hr).1) (derivationMatrixGt K hr).2) :)))

theorem sumIdentity_321 (M : GroundNumberFieldCondition_2) {f : ∀ a, Fin (p a) → Fin (k a)} {z : ∀ a, Fin (q a) → ℂ} {v : ∀ a, Fin (q a) → Fin (k a) → ℂ}
    {t : ∀ a, Fin (q a) → Fin (p a) → ℂ} (hp : PrimrecPredEncCondition Γ p) (hk : PrimrecPredEncCondition Γ k) (hq : PrimrecPredEncCondition Γ q) (hf : Dt Γ f) (hz : MatrixMvPolynomialCondition Γ z)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (k a)) => v a r.1 r.2) (ht : MatrixMvPolynomialCondition Γ fun a (r : Fin (q a) × Fin (p a)) => t a r.1 r.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ j i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0 :=
  algebraicIndependentElim K (fractionRingSubring K hp) (Φ := fun a j => ∀ i, ∑ l, t a l j * (v a l i / z a l) = if i = f a j then 1 else 0) fun _ σ s j hj =>
    algebraicIndependentElim K (fractionRingSubring K (oneLtValuation K s hk)) (Φ := fun e i => ∑ l, t (σ e) l (j e) * (v (σ e) l i / z (σ e) l) = if i = f (σ e) (j e) then 1 else 0)
      fun _ ρ s' i hi => by
        have s₂ := renameEqCoeff K s s'
        have a := uniformPoints_3 K (fractionRingSubring K (oneLtValuation K s₂ hq)) (x := fun e l => t (σ (ρ e)) l (j (ρ e)) * (v (σ (ρ e)) l (i e) / z (σ (ρ e)) l))
          fun _ _ s₃ _ hl => evalGtIdentity K (pAImpl K (renameEqCoeff K s₂ s₃) ht (derivationSubmodule K hl (sumInProof K (renameEqCoeff K s' s₃) hj :)) :)
            (M.2.1 _ _ _ (pAImpl K (renameEqCoeff K s₂ s₃) hvImpl (derivationSubmodule K hl (sumInProof K s₃ hi :)) :) (pAImpl K (renameEqCoeff K s₂ s₃) hz hl :)).2
        exact eq K a (matrixGt_31 K _ (contDiffAtInProof K hi (derivationInProof_11 K (sumInProof K s₂ hf :) (sumInProof K s' hj :))) (linearIndependentIff K _) (tendstoAtTop K _))

end ProjectiveVarieties.E.hFib
