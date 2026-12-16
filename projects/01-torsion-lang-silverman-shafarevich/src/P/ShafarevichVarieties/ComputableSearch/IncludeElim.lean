import P.ShafarevichVarieties.ComputableSearch.RingsPatchesGlobalData
import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace SmoothHypersurfaces.EffectiveFormImpl
open EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory naturalInProof_43
namespace matrixCondition_7

def EffectiveFormInjectiveCondition {ι : Type} [Fintype ι] {p c : ℕ} (E b m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ)
    (v : Fin c → Fin p → Fin p → ℂ) (ξ : Fin c → ℂ) (f : ℂ) : Prop :=
  LeadInlCarrier E τ ∧ f ≠ 0 ∧ ValCondition b y f ∧ (∀ a, τ a ≠ 0 ∧ ValCondition b y (τ a)) ∧
  (∀ j, ξ j ≠ 0 ∧ arithmeticEqMvPolynomial (u j) (v j) ≠ 0 ∧ ValCondition b y (ξ j) ∧ ∀ i, ValCondition b y (u j i) ∧ SubmonoidMatrixSubmoduleIdealData b τ (u j i) fun a => v j a i) ∧
  MvPolynomialSubmoduleSubgroupData b (fun _ : Unit => (0 : ℂ)) (fun j (i : Option (Fin p)) => arithmeticEqMvPolynomial (u j) (v j) ^ m / f / i.elim 1 τ) (fun _ _ => 0) ∧
  MvPolynomialSubmoduleSubgroupData b y (fun j => factorialBound ((arithmeticEqMvPolynomial (u j) (v j) * ξ j) ^ m / f) τ (u j) (ξ j)) fun j => Sum.elim (fun _ => 0) fun _ => (ξ j)⁻¹

structure filterInProof_5 (Γ : EncArrTopEncData) {ι : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] (E b m c : Γ.α → ℕ) {p : Γ.α → ℕ} (y : ∀ a, ι a → ℂ)
    (τ : ∀ a, Fin (p a) → ℂ) : Prop where
  t : PrimrecPrimrecRelCondition Γ ι
  E : PrimrecPredEncCondition Γ E
  b : PrimrecPredEncCondition Γ b
  m : PrimrecPredEncCondition Γ m
  c : PrimrecPredEncCondition Γ c
  p : PrimrecPredEncCondition Γ p
  y : MatrixMvPolynomialCondition Γ y
  τ : MatrixMvPolynomialCondition Γ τ

variable (K : SchemeBranchSmoothCurveIntegralData) (M : GroundNumberFieldCondition_2) (V : MatrixValCondition) (R : MatrixCondition_20) (C : SubalgebraEndCondition_4) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {ι : Γ.α → Type}
  [∀ a, subalgebraEnd_2 (ι a)] {E b m c p : Γ.α → ℕ} {y : ∀ a, ι a → ℂ} {τ : ∀ a, Fin (p a) → ℂ} {f g : Γ.α → ℂ}

include M in
theorem natDegreeBound (hf : matrixInProof_24 Γ f) (hg : matrixInProof_24 Γ g) : matrixInProof_24 Γ fun a => f a / g a := (M.2.1 Γ f g hf hg).2
include M in
theorem lieLeNorm (hf : matrixInProof_24 Γ f) : matrixInProof_24 Γ fun a => (f a)⁻¹ := (M.2.1 Γ f f hf hf).1

include K
theorem filterInProof_5.isPullbackSpec (h : filterInProof_5 Γ E b m c y τ) (w : EncPrimrecCondition Γ Δ σ) : filterInProof_5 Δ (fun e => E (σ e)) (fun e => b (σ e)) (fun e => m (σ e))
    (fun e => c (σ e)) (fun e => y (σ e)) fun e => τ (σ e) :=
  ⟨pYImpl K w h.t, oneLtValuation K w h.E, oneLtValuation K w h.b, oneLtValuation K w h.m, oneLtValuation K w h.c, oneLtValuation K w h.p, (pV K w h.y :), (pV K w h.τ :)⟩

include M
theorem valuationLeOne_11 {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (hp : PrimrecPredEncCondition Γ p) (hu : MatrixMvPolynomialCondition Γ u)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) : matrixInProof_24 Γ fun a => arithmeticEqMvPolynomial (u a) (v a) :=
  M.2.2.2 Γ p (fun a q => v a q.1 q.2 / u a q.2) hp
    (derivationSubmoduleSum K fun _ _ w _ hq => (natDegreeBound M (pAImpl K w hvImpl hq :) (pAImpl K w hu (derivationMatrixGt K hq).2 :) :))

theorem factorialBoundIdentity {u : ∀ a, Fin (p a) → ℂ} (hp : PrimrecPredEncCondition Γ p) (hf : matrixInProof_24 Γ f) (hτ : MatrixMvPolynomialCondition Γ τ) (hu : MatrixMvPolynomialCondition Γ u) (hg : matrixInProof_24 Γ g) :
    MatrixMvPolynomialCondition Γ fun a => factorialBound (f a) (τ a) (u a) (g a) := by
  have y := fractionRingSubring K hp
  have s1 : MatrixMvPolynomialCondition Γ fun a (i : Option (Fin (p a))) => f a / i.elim 1 (τ a) :=
    natDegreeBound M (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun a => Option (Fin (p a))) hf) (elimGt_24 K y hτ)
  have s2 : MatrixMvPolynomialCondition Γ fun a i => (u a i)⁻¹ := lieLeNorm M hu
  have s := elimGt K (derivationGtGt K y) s1 (elimGt_37 K (derivationGtGt_2 K y y) (elimGt K y hu s2) (lieLeNorm M hg))
  exact s

theorem elimInProof_5 (hp : PrimrecPredEncCondition Γ p) (hg : matrixInProof_24 Γ g) : MatrixMvPolynomialCondition Γ fun a =>
    (Sum.elim (fun _ => 0) fun _ => (g a)⁻¹ : Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)) → ℂ) :=
  elimGt K (derivationGtGt K (fractionRingSubring K hp)) (x := fun _ _ => 0) (z := fun a (_ : Option (Fin (p a) ⊕ Fin (p a))) => (g a)⁻¹) (tendstoAtTop K _)
    (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun a => Option (Fin (p a) ⊕ Fin (p a))) (lieLeNorm M hg))

variable [∀ a, Fintype (ι a)]
omit K M in
include V in
theorem isHomogeneousEqEval (h : filterInProof_5 Γ E b m c y τ) (hf : matrixInProof_24 Γ f) : MatrixPderivGtNotAndCases Γ fun a => ValCondition (b a) (y a) (f a) := (V Γ ι h.t b y f h.b h.y hf).2.1

omit M in
include V R in
theorem rtImpl {u : ∀ a, Fin (p a) → ℂ} {v : ∀ a, Fin (p a) → Fin (p a) → ℂ} (h : filterInProof_5 Γ E b m c y τ) (hu : MatrixMvPolynomialCondition Γ u)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (q : Fin (p a) × Fin (p a)) => v a q.1 q.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ i, ValCondition (b a) (y a) (u a i) ∧ SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (u a i) fun l => v a l i :=
  algebraicIndependentElim K (fractionRingSubring K h.p) (Φ := fun a i => ValCondition (b a) (y a) (u a i) ∧ SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (u a i) fun l => v a l i) fun Δ σ w i hi => by
    have h' := h.isPullbackSpec K w
    have x := pAImpl K w hu hi
    have z : MatrixMvPolynomialCondition Δ fun e l => v (σ e) l (i e) := derivationSubmoduleSum K fun _ _ w' _ hl => (pAImpl K (renameEqCoeff K w w') hvImpl (derivationSubmodule K hl (sumInProof K w' hi :) :) :)
    exact analyticAtGtPolynomial K (isHomogeneousEqEval V h' x) ((R Δ (fun e => Fin (p (σ e))) (fractionRingSubring K h'.p) _ _ h'.b h'.τ).2 _ _ x z)

variable {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} {v : ∀ a, Fin (c a) → Fin (p a) → Fin (p a) → ℂ} {ξ : ∀ a, Fin (c a) → ℂ}
include V R C

theorem optionEquivLeftInProof_2 (h : filterInProof_5 Γ E b m c y τ) (hu : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) (hξ : MatrixMvPolynomialCondition Γ ξ) (hf : matrixInProof_24 Γ f) :
    MatrixPderivGtNotAndCases Γ fun a => EffectiveFormInjectiveCondition (E a) (b a) (m a) (y a) (τ a) (u a) (v a) (ξ a) (f a) := by
  have yp := fractionRingSubring K h.p
  have hJImpl : MatrixMvPolynomialCondition Γ fun a j => arithmeticEqMvPolynomial (u a j) (v a j) := derivationSubmoduleSum K fun _ σ w j hj =>
    valuationLeOne_11 K M (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (oneLtValuation K w h.p) (valuationBound_28 K (pV K w hu :) hj :)
      (valuationBound_28 K (pV K w hvImpl :) hj :)
  have s1 := (R Γ (fun a => Fin (p a)) yp E τ h.E h.τ).1
  have s2 := algebraicIndependentElim K yp (Φ := fun a i => τ a i ≠ 0 ∧ ValCondition (b a) (y a) (τ a i)) fun _ _ w _ hi =>
    analyticAtGtPolynomial K (algebraMapNeZero K (pAImpl K w h.τ hi :) :) (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w h.τ hi :) :)
  have s3Impl := algebraicIndependentElim K (fractionRingSubring K h.c) (Φ := fun a j => ξ a j ≠ 0 ∧ arithmeticEqMvPolynomial (u a j) (v a j) ≠ 0 ∧ ValCondition (b a) (y a) (ξ a j) ∧
      ∀ i, ValCondition (b a) (y a) (u a j i) ∧ SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (u a j i) fun l => v a j l i) fun _ σ w j hj =>
    analyticAtGtPolynomial K (algebraMapNeZero K (pAImpl K w hξ hj :) :) (analyticAtGtPolynomial K (algebraMapNeZero K (pAImpl K w hJImpl hj :) :) (analyticAtGtPolynomial K (isHomogeneousEqEval V (h.isPullbackSpec K w) (pAImpl K w hξ hj :) :)
      (rtImpl K V R (u := fun e => u (σ e) (j e)) (v := fun e => v (σ e) (j e)) (h.isPullbackSpec K w) (valuationBound_28 K (pV K w hu :) hj :)
        (valuationBound_28 K (pV K w hvImpl :) hj :))))
  have s4Impl := C Γ (fun _ => Unit) (unitGt K Γ) (fun a => Option (Fin (p a))) b c (fun _ _ => 0)
    (fun a j i => arithmeticEqMvPolynomial (u a j) (v a j) ^ m a / f a / i.elim 1 (τ a)) (fun _ _ _ => 0) (derivationGtGt K yp) h.b h.c (tendstoAtTop K _)
    (derivationSubmoduleSum K fun _ _ w _ hq => (natDegreeBound M (natDegreeBound M (finrankEqSubmodule K (pAImpl K w hJImpl (derivationMatrixGt K hq).1 :) (oneLtValuation K w h.m)) (idealMvPolynomial_4 K w hf))
      (pAImpl K w (elimGt_24 K yp h.τ) (derivationMatrixGt K hq).2 :) :)) (tendstoAtTop K _)
  have cardGt := C Γ ι h.t (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c y
    (fun a j => factorialBound ((arithmeticEqMvPolynomial (u a j) (v a j) * ξ a j) ^ m a / f a) (τ a) (u a j) (ξ a j))
    (fun a j => Sum.elim (fun _ => 0) fun _ => (ξ a j)⁻¹) (derivationGtGt_2 K (derivationGtGt K yp) (derivationGtGt K (derivationGtGt_2 K yp yp))) h.b h.c h.y
    (derivationSubmoduleSum K fun _ _ w _ hq => by
      have j := (derivationMatrixGt K hq).1
      have x := pAImpl K w hξ j
      have s := polynomialInProof K (factorialBoundIdentity K M (oneLtValuation K w h.p) (natDegreeBound M (finrankEqSubmodule K (evalGtIdentity K (pAImpl K w hJImpl j :) x) (oneLtValuation K w h.m)) (idealMvPolynomial_4 K w hf)) (pV K w h.τ :)
        (valuationBound_28 K (pV K w hu :) j :) x) (derivationMatrixGt K hq).2
      exact s)
    (derivationSubmoduleSum K fun _ _ w _ hq => (polynomialInProof K (elimInProof_5 K M (oneLtValuation K w h.p) (pAImpl K w hξ (derivationMatrixGt K hq).1 :)) (derivationMatrixGt K hq).2 :))
  have s := analyticAtGtPolynomial K s1 (analyticAtGtPolynomial K (algebraMapNeZero K hf) (analyticAtGtPolynomial K (isHomogeneousEqEval V h hf) (analyticAtGtPolynomial K s2 (analyticAtGtPolynomial K s3Impl (analyticAtGtPolynomial K s4Impl cardGt)))))
  exact s

theorem q2Impl (h : filterInProof_5 Γ E b m c y τ) (hu : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × Fin (p a)) => u a q.1 q.2)
    (hvImpl : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × Fin (p a) × Fin (p a)) => v a q.1 q.2.1 q.2.2) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ ξ f, EffectiveFormInjectiveCondition (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f :=
  nodeInProof K (fractionRingSubring K h.c) (Φ := fun a ξ => ∃ f, EffectiveFormInjectiveCondition (E a) (b a) (m a) (y a) (τ a) (u a) (v a) ξ f) fun _ σ w ξ hξ =>
    pointSubmodule K (Φ := fun e f => EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e)) (u (σ e)) (v (σ e)) (ξ e) f)
      fun _ ρ w' _ hf => optionEquivLeftInProof_2 K M V R C (u := fun e => u (σ (ρ e))) (v := fun e => v (σ (ρ e))) (ξ := fun e => ξ (ρ e))
        (h.isPullbackSpec K (renameEqCoeff K w w')) (pV K (renameEqCoeff K w w') hu :) (pV K (renameEqCoeff K w w') hvImpl :) (pV K w' hξ :) hf

theorem q4Impl (h : filterInProof_5 Γ E b m c y τ) : MatrixPderivGtNotAndCases Γ fun a => ∃ (u : Fin (c a) → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
    EffectiveFormInjectiveCondition (E a) (b a) (m a) (y a) (τ a) u v ξ f := by
  have yp := fractionRingSubring K h.p
  have pointSubmodule_2 := fractionRingSubring K h.c
  have s := nodeInProof K (submoduleZMod_12 K pointSubmodule_2 yp) (Φ := fun a U => ∃ W : Fin (c a) × Fin (p a) × Fin (p a) → ℂ, ∃ ξ f,
      EffectiveFormInjectiveCondition (E a) (b a) (m a) (y a) (τ a) (fun j i => U (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ σ w U hU =>
    nodeInProof K (pYImpl K w (submoduleZMod_12 K pointSubmodule_2 (submoduleZMod_12 K yp yp)) :) (Φ := fun e W => ∃ ξ f, EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) (m (σ e)) (y (σ e)) (τ (σ e))
      (fun j i => U e (j, i)) (fun j l i => W (j, l, i)) ξ f) fun _ ρ w' W hW =>
        q2Impl K M V R C (u := fun e j i => U (ρ e) (j, i)) (v := fun e j l i => W e (j, l, i)) (h.isPullbackSpec K (renameEqCoeff K w w'))
          (pV K w' hU :) hW
  exact continuousAtGt s fun a => ⟨fun ⟨u, v, r⟩ => ⟨fun q => u q.1 q.2, fun q => v q.1 q.2.1 q.2.2, r⟩, fun ⟨_, _, r⟩ => ⟨_, _, r⟩⟩
end matrixCondition_7

theorem continuousAtCoefficientNormMap : SchemeBranchSmoothCurveIntegralData → GroundNumberFieldCondition_2 → MatrixValCondition → MatrixCondition_20 → SubalgebraEndCondition_4 → SmoothHypersurfacesEffectiveForm_2 := by
  intro K M V R C Γ ι _ _ t E b p y τ hE hb hp hy hτ
  have s := bddSigmaLe K hb (Φ := fun a c => ∃ m ≤ b a, ∃ (u : Fin c → Fin (p a) → ℂ) (v : _) (ξ : _) (f : ℂ),
      matrixCondition_7.EffectiveFormInjectiveCondition (E a) (b a) m (y a) (τ a) u v ξ f) fun _ σ w c hc =>
    bddSigmaLe K (oneLtValuation K w hb) (Φ := fun e m => ∃ (u : Fin (c e) → Fin (p (σ e)) → ℂ) (v : _) (ξ : _) (f : ℂ),
      matrixCondition_7.EffectiveFormInjectiveCondition (E (σ e)) (b (σ e)) m (y (σ e)) (τ (σ e)) u v ξ f) fun _ ρ w' _ hm =>
        matrixCondition_7.q4Impl K M V R C (y := fun e => y (σ (ρ e))) (τ := fun e => τ (σ (ρ e)))
          ⟨pYImpl K (renameEqCoeff K w w') t, oneLtValuation K (renameEqCoeff K w w') hE, oneLtValuation K (renameEqCoeff K w w') hb, hm, oneLtValuation K w' hc, oneLtValuation K (renameEqCoeff K w w') hp,
            (pV K (renameEqCoeff K w w') hy :), (pV K (renameEqCoeff K w w') hτ :)⟩
  exact s

end SmoothHypersurfaces.EffectiveFormImpl
