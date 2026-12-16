import P.ShafarevichVarieties.ComputableSearch.MorHl
import P.ShafarevichVarieties.ComputableSearch.MHg

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C.hcoordEach
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43 ProjectiveVarieties.E
attribute [local irreducible] TotalDegreeMatrixCondition matrixInProof_24 MatrixPderivGtNotAndCases Dt PrimrecPrimrecRelCondition EncPrimrecCondition

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ : EncArrTopEncData} {V A B I : Γ.α → Type} [∀ a, subalgebraEnd_2 (V a)] [∀ a, subalgebraEnd_2 (A a)] [∀ a, subalgebraEnd_2 (B a)] [∀ a, subalgebraEnd_2 (I a)] [∀ a, Fintype (V a)]
  (t : PrimrecPrimrecRelCondition Γ V) {x : ∀ a, V a → ℂ} {E m : Γ.α → ℕ} {S : ∀ a, Set (V a → ℂ)}
include K t

theorem natDegreeBound {f : ∀ a, MvPolynomial (V a) ℂ} (hf : TotalDegreeMatrixCondition Γ f) (hx : MatrixMvPolynomialCondition Γ x) {w : ∀ a, V a → ℂ} (hw : MatrixMvPolynomialCondition Γ w) :
    matrixInProof_24 Γ fun a => ∑ i, eval (x a) (pderiv i (f a)) * w a i :=
  euclideanSpace.starIdentity_4 K t (x := fun a i => eval (x a) (pderiv i (f a)) * w a i) fun _ σ m _ hi =>
    evalGtIdentity K (aevalEqEval K (x := fun b => x (σ b)) (pYImpl K m t) (pderivGt_5 K (pYImpl K m t) (pPImpl K m hf) hi) (pV K m hx)) (pAImpl K m hw hi)

theorem matrixGtEval {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ} (hh : TotalDegreeMatrixCondition (Γ.ixImpl fun a => V a × A a) fun z => h z.1 z.2)
    (hM : TotalDegreeMatrixCondition (Γ.ixImpl fun a => A a × B a) fun z => M z.1 z.2) (hE : PrimrecPredEncCondition Γ E) (hm : PrimrecPredEncCondition Γ m) (hx : MatrixMvPolynomialCondition Γ x) {u u' : ∀ a, V a × A a} {κ : ∀ a, B a} (hu : Dt Γ u)
    (hu' : Dt Γ u') (hκ : Dt Γ κ) : matrixInProof_24 Γ fun a => x a (u' a).1 ^ E a * eval (x a) (h a (u a)) * eval (x a) (M a ((u' a).2, κ a)) ^ m a := by
  have a1 := finrankEqSubmodule K (polynomialInProof K hx (derivationMatrixGt K hu').1) hE
  have a2 := aevalEqEval K (x := x) t (CardMvPolynomialCondition_2.morSelGt K (G := h) hh hu) hx
  have a3 := aevalEqEval K (x := x) t (CardMvPolynomialCondition_2.morSelGt K (G := M) hM (derivationSubmodule K (derivationMatrixGt K hu').2 hκ)) hx
  exact evalGtIdentity K (evalGtIdentity K a1 a2) (finrankEqSubmodule K a3 hm)

variable [∀ a, Fintype (A a)] [∀ a, Fintype (B a)] [∀ a, Fintype (I a)] (tA : PrimrecPrimrecRelCondition Γ A) (tB : PrimrecPrimrecRelCondition Γ B) (addBoundGt : PrimrecPrimrecRelCondition Γ I)

include tA tB in
theorem existsCastSubmatrix (s : mvPolynomialInProof_2 Γ S) {h : ∀ a, V a × A a → MvPolynomial (V a) ℂ} {M : ∀ a, A a × B a → MvPolynomial (V a) ℂ}
    (hh : TotalDegreeMatrixCondition (Γ.ixImpl fun a => V a × A a) fun z => h z.1 z.2) (hM : TotalDegreeMatrixCondition (Γ.ixImpl fun a => A a × B a) fun z => M z.1 z.2) (hE : PrimrecPredEncCondition Γ E) (hm : PrimrecPredEncCondition Γ m) {u : ∀ a, V a × A a} (hu : Dt Γ u) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ v : (V a × A a) × B a, ∀ x ∈ S a, x v.1.1 ^ E a * eval x (h a (u a)) * eval x (M a (v.1.2, v.2)) ^ m a =
      x (u a).1 ^ E a * eval x (h a v.1) * eval x (M a ((u a).2, v.2)) ^ m a := by
  refine algebraicIndependentElim K (submoduleZMod_12 K (submoduleZMod_12 K t tA) tB) fun Δ σ n v hvImpl => ?_
  refine CardMvPolynomialCondition_2.mvPolynomialInlIdentityMem K (pYImpl K n t) (pS K n s) (Φ := fun b x => x (v b).1.1 ^ E (σ b) * eval x (h (σ b) (u (σ b))) * eval x (M (σ b) ((v b).1.2, (v b).2)) ^ m (σ b) =
    x (u (σ b)).1 ^ E (σ b) * eval x (h (σ b) (v b).1) * eval x (M (σ b) ((u (σ b)).2, (v b).2)) ^ m (σ b)) fun Θ τ n' x hx => ?_
  have c := renameEqCoeff K n n'
  have k := fun u u' hu hu' => matrixGtEval K (pYImpl K c t) (h := fun b => h (σ (τ b))) (M := fun b => M (σ (τ b))) (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := h) hh) (CardMvPolynomialCondition_2.morMvPolynomialGt K c (G := M) hM)
    (oneLtValuation K c hE) (oneLtValuation K c hm) hx (u := u) (u' := u') hu hu' (sumInProof K n' (derivationMatrixGt K hvImpl).2 :)
  exact eq K (k _ _ (sumInProof K c hu :) (sumInProof K n' (derivationMatrixGt K hvImpl).1 :)) (k _ _ (sumInProof K n' (derivationMatrixGt K hvImpl).1 :) (sumInProof K c hu :))

variable {g : ∀ a, I a → MvPolynomial (V a) ℂ} (hg : TotalDegreeMatrixCondition (Γ.ixImpl I) fun z => g z.1 z.2) (hx : MatrixMvPolynomialCondition Γ x) {w : ∀ a, B a → V a → ℂ}
  (hw : MatrixMvPolynomialCondition Γ fun a (u : B a × V a) => w a u.1 u.2)
include tB addBoundGt hg hx hw

theorem degreeEqValuation : MatrixPderivGtNotAndCases Γ fun a => ∀ b j, ∑ i, eval (x a) (pderiv i (g a j)) * w a b i = 0 := by
  refine algebraicIndependentElim K tB fun Δ σ n b hb => ?_
  refine algebraicIndependentElim K (pYImpl K n addBoundGt) (Φ := fun z j => ∑ i, eval (x (σ z)) (pderiv i (g (σ z) j)) * w (σ z) (b z) i = 0) fun Θ τ n' j hj => ?_
  have c := renameEqCoeff K n n'
  exact eq K (natDegreeBound K (pYImpl K c t) (x := fun z => x (σ (τ z))) (CardMvPolynomialCondition_2.natDegreeEqEval K c (G := g) hg hj) (pV K c hx) (euclideanSpace.row K c (g := w) hw (sumInProof K n' hb :))) (tendstoAtTop K Θ)

theorem finrankLeMinpoly : MatrixPderivGtNotAndCases Γ fun a => ∀ c : I a → ℂ, ∑ i, c i * eval (x a) (g a i) = 0 →
    (∀ b, ∑ i, c i * ∑ j, eval (x a) (pderiv j (g a i)) * w a b j = 0) → c = 0 := by
  refine avImpl K addBoundGt fun Δ σ n c hc => integrableGtNorm K (eq K ?_ (tendstoAtTop K Δ)) (integrableGtNorm K ?_ ?_)
  · refine euclideanSpace.starIdentity_4 K (pYImpl K n addBoundGt) (x := fun z i => c z i * eval (x (σ z)) (g (σ z) i)) fun Θ τ n' i hi => ?_
    have k := renameEqCoeff K n n'
    exact evalGtIdentity K (pAImpl K n' hc hi) (aevalEqEval K (x := fun z => x (σ (τ z))) (pYImpl K k t) (CardMvPolynomialCondition_2.natDegreeEqEval K k (G := g) hg hi) (pV K k hx))
  · refine algebraicIndependentElim K (pYImpl K n tB) (Φ := fun z b => ∑ i, c z i * ∑ j, eval (x (σ z)) (pderiv j (g (σ z) i)) * w (σ z) b j = 0)
      fun Θ τ n' b hb => eq K ?_ (tendstoAtTop K Θ)
    have k := renameEqCoeff K n n'
    refine euclideanSpace.starIdentity_4 K (pYImpl K k addBoundGt) (x := fun z i => c (τ z) i * ∑ j, eval (x (σ (τ z))) (pderiv j (g (σ (τ z)) i)) * w (σ (τ z)) (b z) j)
      fun Λ ρ n'' i hi => ?_
    have k' := renameEqCoeff K k n''
    exact evalGtIdentity K (pAImpl K (renameEqCoeff K n' n'') hc hi) (natDegreeBound K (pYImpl K k' t) (x := fun z => x (σ (τ (ρ z)))) (CardMvPolynomialCondition_2.natDegreeEqEval K k' (G := g) hg hi) (pV K k' hx)
      (euclideanSpace.row K k' (g := w) hw (sumInProof K n'' hb :)))
  · exact continuousAtGt (algebraicIndependentElim K (pYImpl K n addBoundGt) (Φ := fun z i => c z i = 0) fun Θ τ n' i hi => eq K (pAImpl K n' hc hi) (tendstoAtTop K Θ)) fun _ => funext_iff

omit hx hw in
include tA in
theorem ex (s : mvPolynomialInProof_2 Γ S) {U : Γ.α → Type} [∀ a, subalgebraEnd_2 (U a)] [∀ a, Fintype (U a)] (nInProof_4 : PrimrecPrimrecRelCondition Γ U) {h : ∀ a, A a × U a → MvPolynomial (V a) ℂ}
    (hh : TotalDegreeMatrixCondition (Γ.ixImpl fun a => A a × U a) fun z => h z.1 z.2) : MatrixPderivGtNotAndCases Γ fun a => ∃ (x : V a → ℂ) (u : U a) (w : B a → V a → ℂ), x ∈ S a ∧
      (∀ b j, ∑ i, eval x (pderiv i (g a j)) * w b i = 0) ∧ ∀ c : A a → ℂ, ∑ i, c i * eval x (h a (i, u)) = 0 →
        (∀ b, ∑ i, c i * ∑ j, eval x (pderiv j (h a (i, u))) * w b j = 0) → c = 0 := by
  refine nodeInProof K t fun Δ σ n x hx => ?_
  refine CardMvPolynomialCondition_2.xiImpl K (pYImpl K n nInProof_4) (Φ := fun z u => ∃ w : B (σ z) → V (σ z) → ℂ, x z ∈ S (σ z) ∧ (∀ b j, ∑ i, eval (x z) (pderiv i (g (σ z) j)) * w b i = 0) ∧
    ∀ c : A (σ z) → ℂ, ∑ i, c i * eval (x z) (h (σ z) (i, u)) = 0 → (∀ b, ∑ i, c i * ∑ j, eval (x z) (pderiv j (h (σ z) (i, u))) * w b j = 0) → c = 0)
    fun Θ τ n' u hu => ?_
  have k := renameEqCoeff K n n'
  refine euclideanSpace.inlInProof K (pYImpl K k t) (pYImpl K k tB) (Φ := fun z w => x (τ z) ∈ S (σ (τ z)) ∧ (∀ b j, ∑ i, eval (x (τ z)) (pderiv i (g (σ (τ z)) j)) * w b i = 0) ∧
    ∀ c : A (σ (τ z)) → ℂ, ∑ i, c i * eval (x (τ z)) (h (σ (τ z)) (i, u z)) = 0 →
      (∀ b, ∑ i, c i * ∑ j, eval (x (τ z)) (pderiv j (h (σ (τ z)) (i, u z))) * w b j = 0) → c = 0) fun Λ ρ n'' w hw => ?_
  have k' := renameEqCoeff K k n''
  have valuationLtOne_9 : MatrixMvPolynomialCondition Λ fun z => x (τ (ρ z)) := (pV K (renameEqCoeff K n' n'') hx :)
  have p := euclideanSpace.mulIdentity_5 K (Γ := Λ) (G := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) fun _ _ o _ hi =>
    (CardMvPolynomialCondition_2.natDegreeEqEval K (renameEqCoeff K k' o) (G := h) hh (derivationSubmodule K hi (sumInProof K (renameEqCoeff K n'' o) hu :) :) :)
  exact analyticAtGtPolynomial K (zModIff K (pYImpl K k' t) (S := fun z => S (σ (τ (ρ z)))) (pS K k' s) valuationLtOne_9) (analyticAtGtPolynomial K
    (degreeEqValuation K (pYImpl K k' t) (pYImpl K k' tB) (pYImpl K k' addBoundGt) (g := fun z => g (σ (τ (ρ z)))) (CardMvPolynomialCondition_2.morMvPolynomialGt K k' (G := g) hg) valuationLtOne_9 hw)
    (finrankLeMinpoly K (pYImpl K k' t) (pYImpl K k' tB) (pYImpl K k' tA) (g := fun z i => h (σ (τ (ρ z))) (i, u (ρ z))) p valuationLtOne_9 hw))
end ProjectiveVarieties.C.hcoordEach
