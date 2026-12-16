import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.hcoordEach
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

theorem evalIdentity_29 {V : Type} [Fintype V] (q : MvPolynomial V ℂ) (b : ℕ) : q.IsHomogeneous b ↔ ∀ x : V → ℂ, ∑ i, x i * eval x (pderiv i q) = b * eval x q := by
  classical
  have e : ∀ (q : MvPolynomial V ℂ) α, (∑ i, X i * pderiv i q).coeff α = (α.degree : ℕ) * q.coeff α := fun q α => by
    induction q using MvPolynomial.induction_on' with
    | monomial m r =>
      rw [Finset.sum_congr rfl fun i _ => X_mul_pderiv_monomial, ← Finset.sum_smul, ← Finsupp.degree_eq_sum, ← map_nsmul, coeff_monomial, coeff_monomial]
      split_ifs with h
      · rw [h, nsmul_eq_mul]
      · rw [mul_zero]
    | add p q a b =>
      have ad : ∀ u v : MvPolynomial V ℂ, (u + v).coeff α = u.coeff α + v.coeff α := fun u v => (lcoeff ℂ α).map_add u v
      simp only [map_add, mul_add, Finset.sum_add_distrib, ad, a, b]
  refine ⟨fun h x => by simpa using congrArg (eval x) h.sum_X_mul_pderiv, fun h => q.as_sum ▸ IsHomogeneous.sum _ _ _ fun α m => isHomogeneous_monomial _ ?_⟩
  have := e q α
  rw [show ∑ i, X i * pderiv i q = C (b : ℂ) * q from MvPolynomial.funext fun x => by simpa using h x, coeff_C_mul] at this
  exact_mod_cast (mul_right_cancel₀ (mem_support_iff.1 m) this).symm

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {V J : Γ.α → Type} [∀ a, subalgebraEnd_2 (V a)] [∀ a, subalgebraEnd_2 (J a)] {b : Γ.α → ℕ} {q f : ∀ a, MvPolynomial (V a) ℂ} {Z : Γ.α → Set ℂ}
include K
theorem valuationBound_13 (m : EncPrimrecCondition Γ Δ σ) {G : ∀ a, J a → MvPolynomial (V a) ℂ} (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {j : ∀ z, J (σ z)} (hj : Dt Δ j) : TotalDegreeMatrixCondition Δ fun z => G (σ z) (j z) :=
  (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
variable [∀ a, Fintype (V a)] (t : PrimrecPrimrecRelCondition Γ V)
include t
theorem xiImpl {Φ : ∀ a, V a → Prop} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ z, V (σ z), Dt Δ i → MatrixPderivGtNotAndCases Δ fun z => Φ (σ z) (i z)) : MatrixPderivGtNotAndCases Γ fun a => ∃ i, Φ a i :=
  intermediateFieldEqTrdeg K t (P := fun z => Φ z.1 z.2) (h _ _ (sigmaInProof_2 K Γ V) _ (morMatrixGt K Γ V))
theorem siImpl {F : ∀ a, V a → ℂ} (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ i : ∀ z, V (σ z), Dt Δ i → matrixInProof_24 Δ fun z => F (σ z) (i z)) : matrixInProof_24 Γ fun a => ∑ i, F a i :=
  smImpl K t (F := fun z => F z.1 z.2) (h _ _ (sigmaInProof_2 K Γ V) _ (morMatrixGt K Γ V))
theorem insertMembership_4 {y : ∀ a, V a → ℂ} (h : MatrixMvPolynomialCondition Γ y) : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ insert 0 (Set.range (y a))} :=
  tautoIffDefGt K (eq K (succPos K Γ) (tendstoAtTop K _)) (xiImpl K (pYImpl K (sigmaInProof K Γ fun _ => Unit) t) (Φ := fun z i => y z.1 i = z.2 ()) fun _ _ m _ hi =>
    eq K (pAImpl K (renameEqCoeff K (sigmaInProof K Γ fun _ => Unit) m) h hi) (idealMvPolynomial_4 K m (succPos K Γ)))
theorem rNeAlgebraMap (hZImpl : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (h : TotalDegreeMatrixCondition Γ q) : MatrixPderivGtNotAndCases Γ fun a => ∀ α, (q a).coeff α ∈ Z a :=
  continuousAtGt (natNatGtGt K (unitGt K Γ) (integrableGtNorm K ((K.mNePolynomial Γ V t).2 q h).2.1 hZImpl)) fun a => ⟨fun p _ ⟨m, e⟩ => (e ▸ p m : _ ∈ Z a), fun p α => p (fun _ => (q a).coeff α) ⟨α, rfl⟩⟩
theorem computablePredIdentity (h : TotalDegreeMatrixCondition Γ q) (h' : TotalDegreeMatrixCondition Γ f) : MatrixPderivGtNotAndCases Γ fun a => q a = f a := continuousAtGt (natNatGtGt K t (eq K h.2 h'.2)) fun _ => MvPolynomial.funext_iff
theorem evalGt (h : TotalDegreeMatrixCondition Γ q) : MatrixPderivGtNotAndCases Γ fun a => q a = 0 := continuousAtGt (natNatGtGt K t (eq K h.2 (tendstoAtTop K _))) fun _ => by simp only [MvPolynomial.funext_iff, map_zero]
theorem totalDegreeGt_2 (h : TotalDegreeMatrixCondition Γ q) (hb : PrimrecPredEncCondition Γ b) : MatrixPderivGtNotAndCases Γ fun a => (q a).totalDegree ≤ b a :=
  continuousAtGt (nodeInProof K (derivationGt K (derivationGtGt K t) hb) (Φ := fun a c => q a = mvPolynomialInProof_42 c) fun Δ _ m c hc => computablePredIdentity K (pYImpl K m t) (pPImpl K m h) (((K.mNePolynomial Δ _ (pYImpl K m t)).1 _ (oneLtValuation K m hb)).2.1 c hc))
    fun a => ((K.mNePolynomial Γ V t).1 b hb).1 a _
theorem hom (h : TotalDegreeMatrixCondition Γ q) (hb : PrimrecPredEncCondition Γ b) : MatrixPderivGtNotAndCases Γ fun a => (q a).IsHomogeneous (b a) :=
  continuousAtGt (avImpl K t (Φ := fun a x => ∑ i, x i * eval x (pderiv i (q a)) = b a * eval x (q a)) fun _ σ m x hx => eq K
    (siImpl K (pYImpl K m t) (F := fun z i => x z i * eval (x z) (pderiv i (q (σ z)))) fun _ _ m' _ hi => evalGtIdentity K (pAImpl K m' hx hi)
      (aevalEqEval K (pYImpl K (renameEqCoeff K m m') t) (pderivGt_5 K (pYImpl K (renameEqCoeff K m m') t) (pPImpl K (renameEqCoeff K m m') h) hi) (pV K m' hx)))
    (evalGtIdentity K (matrixInProof_26 K (oneLtValuation K m hb)) (aevalEqEval K (pYImpl K m t) (pPImpl K m h) hx))) fun _ => evalIdentity_29 _ _
variable [∀ a, Fintype (J a)] (t' : PrimrecPrimrecRelCondition Γ J) (hb : PrimrecPredEncCondition Γ b)
include t' hb
theorem totalDegreeGt {P : ∀ a, (J a → MvPolynomial (V a) ℂ) → Prop} (h : ∀ Δ σ (q : ∀ z, J (σ z) → MvPolynomial (V (σ z)) ℂ), EncPrimrecCondition Γ Δ σ →
    (TotalDegreeMatrixCondition (Δ.ixImpl fun z => J (σ z)) fun z => q z.1 z.2) → MatrixPderivGtNotAndCases Δ fun z => P (σ z) (q z)) : MatrixPderivGtNotAndCases Γ fun a => ∃ q, (∀ j, (q j).totalDegree ≤ b a) ∧ P a q := by
  refine continuousAtGt (nodeInProof K (submoduleZMod_12 K t' (derivationGt K (derivationGtGt K t) hb)) (Φ := fun a c => P a fun j => mvPolynomialInProof_42 fun w => c (j, w)) fun Δ σ m c hc => h Δ σ _ m ?_) fun a => ⟨fun ⟨q, d, p⟩ => ?_,
    fun ⟨c, p⟩ => ⟨_, fun j => (((K.mNePolynomial Γ V t).1 b hb).1 a _).2 ⟨_, rfl⟩, p⟩⟩
  · have m' := sigmaInProof_2 K Δ fun z => J (σ z)
    exact ((K.mNePolynomial _ _ (pYImpl K (renameEqCoeff K m m') t)).1 _ (oneLtValuation K (renameEqCoeff K m m') hb)).2.1 (fun z w => c z.1 (z.2, w)) (valuationBound_28 K (pV K m' hc) (morMatrixGt K Δ fun z => J (σ z)))
  · choose c hc using fun j => (((K.mNePolynomial Γ V t).1 b hb).1 a _).1 (d j)
    exact ⟨fun u => c u.1 u.2, (funext hc : q = _) ▸ p⟩
theorem mvPolynomialEqSum {H : ∀ a, J a → MvPolynomial (V a) ℂ} (hH : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => H z.1 z.2) (hZImpl : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (hf : TotalDegreeMatrixCondition Γ f) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ q : J a → MvPolynomial (V a) ℂ, (∀ j, (q j).totalDegree ≤ b a ∧ ∀ α, (q j).coeff α ∈ Z a) ∧ f a = ∑ j, q j * H a j :=
  continuousAtGt (totalDegreeGt K t t' hb (P := fun a q => (∀ j α, (q j).coeff α ∈ Z a) ∧ ∀ x, eval x (f a) = ∑ j, eval x (q j) * eval x (H a j)) fun _ σ q m hq => analyticAtGtPolynomial K
    (algebraicIndependentElim K (pYImpl K m t') (Φ := fun z j => ∀ α, (q z j).coeff α ∈ Z (σ z)) fun _ _ m' _ hj => rNeAlgebraMap K (pYImpl K (renameEqCoeff K m m') t) (pS K (renameEqCoeff K m m') hZImpl) (valuationBound_13 K m' hq hj))
    (avImpl K (pYImpl K m t) (Φ := fun z x => eval x (f (σ z)) = ∑ j, eval x (q z j) * eval x (H (σ z) j)) fun _ τ m' x hx => eq K (aevalEqEval K (pYImpl K (renameEqCoeff K m m') t) (pPImpl K (renameEqCoeff K m m') hf) hx)
      (siImpl K (pYImpl K (renameEqCoeff K m m') t') (F := fun z j => eval (x z) (q (τ z) j) * eval (x z) (H (σ (τ z)) j)) fun _ _ m'' _ hj =>
        evalGtIdentity K (aevalEqEval K (pYImpl K (renameEqCoeff K m (renameEqCoeff K m' m'')) t) (valuationBound_13 K (renameEqCoeff K m' m'') hq hj) (pV K m'' hx)) (aevalEqEval K (pYImpl K (renameEqCoeff K m (renameEqCoeff K m' m'')) t) (valuationBound_13 K (renameEqCoeff K m (renameEqCoeff K m' m'')) hH hj) (pV K m'' hx)))))
    fun _ => exists_congr fun _ => by simp only [forall_and, and_assoc, MvPolynomial.funext_iff, map_sum, map_mul]

end ProjectiveVarieties.E.hcoordEach
