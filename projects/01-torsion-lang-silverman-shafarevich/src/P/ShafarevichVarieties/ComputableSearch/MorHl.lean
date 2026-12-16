import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.CardMvPolynomialCondition_2
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, subalgebraEnd_2 (V a)] {G : ∀ a, J a → MvPolynomial (V a) ℂ}
  {e : Γ.α → ℕ} {x y : ∀ a, V a → ℂ} {S : ∀ a, Set (V a → ℂ)}
include K
theorem natDegreeEqEval (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Dt Δ j) : TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b) :=
  (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem morSelGt (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {j : ∀ a, J a} (hj : Dt Γ j) : TotalDegreeMatrixCondition Γ fun a => G a (j a) := (natDegreeEqEval K (K.mor Γ J).1 h hj :)
theorem morMvPolynomialGt (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) : TotalDegreeMatrixCondition (Δ.ixImpl fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (natDegreeEqEval K (renameEqCoeff K m (sigmaInProof_2 K Δ fun b => J (σ b))) h (morMatrixGt K Δ fun b => J (σ b)) :)
theorem selImpl (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {ι : ∀ a, Fin (e a) → J a} (hι : Dt Γ ι) : TotalDegreeMatrixCondition (Γ.ixImpl fun a => Fin (e a)) fun z => (G z.1 ∘ ι z.1) z.2 :=
  (natDegreeEqEval K (sigmaInProof_2 K Γ fun a => Fin (e a)) h (derivationInProof_11 K (sumInProof K (sigmaInProof_2 K Γ fun a => Fin (e a)) hι) (morMatrixGt K Γ fun a => Fin (e a))) :)
theorem inrGt {v : ∀ a, V a} (h : Dt Γ v) : Dt Γ fun a => (.inr (v a) : J a ⊕ V a) := ((K.mulEqPow_2 Γ V J fun _ => 0).2.2.2.2.2.2.1 v h).2.2.1
theorem univMembership_4 (Γ : EncArrTopEncData) : mvPolynomialInProof_2 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := continuousAtGt (eq K (tendstoAtTop K _) (tendstoAtTop K _)) fun _ => ⟨fun _ => rfl, fun _ => trivial⟩
theorem isMaximalIffAlgebraMap (he : PrimrecPredEncCondition Γ e) (hx : MatrixMvPolynomialCondition Γ x) : TotalDegreeMatrixCondition (Γ.ixImpl fun a => Fin (e a) → V a) fun z => ∏ i, (X (z.2 i) - C (x z.1 (z.2 i)) : MvPolynomial (V z.1) ℂ) := by
  have m := sigmaInProof_2 K Γ fun a => Fin (e a) → V a
  refine ⟨⟨_, oneLtValuation K m he, fun z => (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun i _ =>
    (totalDegree_sub _ _).trans (max_le (totalDegree_X _).le ((totalDegree_C _).trans_le zero_le_one))).trans (by simp))⟩, ?_⟩
  have m1 := sigmaInProof K (Γ.ixImpl fun a => Fin (e a) → V a) fun z => V z.1
  have prodEqMul := sigmaInProof_2 K ((Γ.ixImpl fun a => Fin (e a) → V a).comapIffValuation_3 fun z => V z.1) fun z => Fin (e z.1.1)
  have d := derivationInProof_11 K (sumInProof K (renameEqCoeff K m1 prodEqMul) (morMatrixGt K Γ fun a => Fin (e a) → V a)) (morMatrixGt K ((Γ.ixImpl fun a => Fin (e a) → V a).comapIffValuation_3 fun z => V z.1) fun z => Fin (e z.1.1))
  have s := injectiveIdentity K (pAImpl K prodEqMul (valueEqZero_36 K (Γ.ixImpl fun a => Fin (e a) → V a) fun z => V z.1) d) (pAImpl K (renameEqCoeff K (renameEqCoeff K m m1) prodEqMul) hx d)
  exact matrixInProof_199 (degreeOfEqMinpoly K (fractionRingSubring K (oneLtValuation K (renameEqCoeff K m m1) he)) s) fun z => by simp
variable [∀ a, Fintype (V a)] (t : PrimrecPrimrecRelCondition Γ V)
include t
theorem xiImpl {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ b, V (σ b), Dt Δ i → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (i b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ i, Φ a i :=
  (intermediateFieldEqTrdeg K t (h _ _ (sigmaInProof_2 K Γ V) _ (morMatrixGt K Γ V)) :)
theorem inlIdentity_2 (hx : MatrixMvPolynomialCondition Γ x) (hy : MatrixMvPolynomialCondition Γ y) : matrixInProof_24 Γ fun a => ∑ i, x a i * y a i := (smImpl K t (evalGtIdentity K hx hy) :)
theorem mvPolynomialInlIdentityMem (s : mvPolynomialInProof_2 Γ S) {Φ : ∀ a, (V a → ℂ) → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ x : ∀ b, V (σ b) → ℂ, MatrixMvPolynomialCondition Δ x → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (x b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ x ∈ S a, Φ a x :=
  avImpl K t fun Δ σ m x hx => integrableGtNorm K (zModIff K (pYImpl K m t) (pS K m s) hx) (h Δ σ m x hx)
theorem aevalEqSpan (s : mvPolynomialInProof_2 Γ S) : MatrixPderivGtNotAndCases Γ fun a => ∀ l : V a → ℂ, (∀ x ∈ S a, ∑ i, l i * x i = 0) → l = 0 :=
  avImpl K t fun Δ _ m _ hl => integrableGtNorm K (mvPolynomialInlIdentityMem K (pYImpl K m t) (pS K m s) fun Θ _ m' _ hx => eq K (inlIdentity_2 K (pYImpl K (renameEqCoeff K m m') t) (pV K m' hl) hx) (tendstoAtTop K Θ))
    (comapIffValuation_10 K (pYImpl K m t) hl (y := fun _ => 0) (tendstoAtTop K _))
theorem valuationBound_4 (s : mvPolynomialInProof_2 Γ S) {f : ∀ a, MvPolynomial (V a) ℂ} (hf : TotalDegreeMatrixCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => ∀ x ∈ S a, eval x (f a) = 0 :=
  mvPolynomialInlIdentityMem K t s fun Δ _ m _ hx => eq K (aevalEqEval K (pYImpl K m t) (pPImpl K m hf) hx) (tendstoAtTop K Δ)
theorem natDegreeNeEval (s : mvPolynomialInProof_2 Γ S) (he : PrimrecPredEncCondition Γ e) {g : ∀ a, V a → MvPolynomial (V a) ℂ} (hg : TotalDegreeMatrixCondition (Γ.ixImpl V) fun z => g z.1 z.2) :
    MatrixPderivGtNotAndCases Γ fun a => (∀ x ∈ S a, ∀ l l', x l' ^ e a * eval x (g a l) = x l ^ e a * eval x (g a l')) →
      ∃ f : V a → ℂ, ∀ x ∈ S a, ∀ l, eval x (g a l) = x l ^ e a * ∑ i, f i * x i := by
  have k : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ (x : ∀ b, V (σ b) → ℂ) (l l' : ∀ b, V (σ b)), MatrixMvPolynomialCondition Δ x → Dt Δ l → Dt Δ l' →
      matrixInProof_24 Δ fun b => x b (l' b) ^ e (σ b) * eval (x b) (g (σ b) (l b)) := fun Δ σ m x l l' hx hl hl' =>
    evalGtIdentity K (finrankEqSubmodule K (polynomialInProof K hx hl') (oneLtValuation K m he)) (aevalEqEval K (pYImpl K m t) (natDegreeEqEval K m hg hl) hx)
  refine integrableGtNorm K (mvPolynomialInlIdentityMem K t s fun Δ σ m x hx => algebraicIndependentElim K (pYImpl K m t) fun Θ τ m₁ l hl => algebraicIndependentElim K (pYImpl K (renameEqCoeff K m m₁) t) fun Ξ ρ m₂ l' hl' => ?_)
    (nodeInProof K t fun Δ σ m f hf => mvPolynomialInlIdentityMem K (pYImpl K m t) (pS K m s) fun Θ τ m₁ x hx => algebraicIndependentElim K (pYImpl K (renameEqCoeff K m m₁) t) fun Ξ ρ m₂ l hl => ?_)
  · have hx' := pV K (renameEqCoeff K m₁ m₂) hx
    have hl₂ := sumInProof K m₂ hl
    exact (eq K (k Ξ _ (renameEqCoeff K (renameEqCoeff K m m₁) m₂) _ _ _ hx' hl₂ hl') (k Ξ _ (renameEqCoeff K (renameEqCoeff K m m₁) m₂) _ _ _ hx' hl' hl₂) :)
  · have M := renameEqCoeff K (renameEqCoeff K m m₁) m₂
    have hx' := pV K m₂ hx
    have hf' := pV K (renameEqCoeff K m₁ m₂) hf
    exact (eq K (aevalEqEval K (pYImpl K M t) (natDegreeEqEval K M hg hl) hx') (evalGtIdentity K (finrankEqSubmodule K (polynomialInProof K hx' hl) (oneLtValuation K M he)) (inlIdentity_2 K (pYImpl K M t) hf' hx')) :)
end ProjectiveVarieties.E.CardMvPolynomialCondition_2
