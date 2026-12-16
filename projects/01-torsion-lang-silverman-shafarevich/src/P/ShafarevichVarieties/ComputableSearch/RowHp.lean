import P.ShafarevichVarieties.ComputableSearch.SigmaNum

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.E.ClosedConditionSubmoduleCondition
open MvPolynomial EffectiveDefinability EffectiveDefinability.subalgebraInProof_5 EffectiveDefinability.NotForallNotIffDefTheory SmoothHypersurfaces.EffectiveFormImpl.naturalInProof_43

variable (K : SchemeBranchSmoothCurveIntegralData) {Γ Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} {J V : Γ.α → Type} [∀ a, subalgebraEnd_2 (J a)] [∀ a, subalgebraEnd_2 (V a)] {n e N : Γ.α → ℕ} {Z : Γ.α → Set ℂ} {t : Γ.α → ℂ}
include K
theorem morMvPolynomialGt (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) {j : ∀ b, J (σ b)} (hj : Dt Δ j) : TotalDegreeMatrixCondition Δ fun b => G (σ b) (j b) :=
  (pPImpl K (((K.mor Γ J).2.2.2.2.2 Δ σ m).2.1 j hj) h :)
theorem sigmaGt (G : ∀ a, J a → MvPolynomial (V a) ℂ) (m : EncPrimrecCondition Γ Δ σ) (h : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) : TotalDegreeMatrixCondition (Δ.ixImpl fun b => J (σ b)) fun z => G (σ z.1) z.2 :=
  (morMvPolynomialGt K G (renameEqCoeff K m (sigmaInProof_2 K Δ fun b => J (σ b))) h (morMatrixGt K Δ fun b => J (σ b)) :)
theorem mvPolynomialUnivLe (hn : PrimrecPredEncCondition Γ n) {Φ : Γ.α → ℕ → Prop} (h : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ m : Δ.α → ℕ, PrimrecPredEncCondition Δ m → MatrixPderivGtNotAndCases Δ fun b => Φ (σ b) (m b)) :
    MatrixPderivGtNotAndCases Γ fun a => ∀ m ≤ n a, Φ a m :=
  continuousAtGt (notAevalOneNeZero K (bddSigmaLe K hn (Φ := fun a m => ¬ Φ a m) fun Δ σ m k hk => notAevalOneNeZero K (h Δ σ m k hk))) fun _ => by simp
theorem intermediateFieldBound (h : PrimrecPredEncCondition Γ n) : PrimrecPredEncCondition Γ fun a => n a + 1 := (addGt_3 K h (coeffEqSupport 1) :)
theorem univMembership_8 (Γ : EncArrTopEncData) : mvPolynomialInProof_2 Γ fun _ => {u : Unit → ℂ | u () ∈ (Set.univ : Set ℂ)} := continuousAtGt (eq K (tendstoAtTop K _) (tendstoAtTop K _)) fun _ => by simp
theorem unitGtMvPolynomialMem (h : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (ht : matrixInProof_24 Γ t) : MatrixPderivGtNotAndCases Γ fun a => t a ∈ Z a :=
  (zModIff K (unitGt K Γ) h (x := fun a _ => t a) (idealMvPolynomial_4 K (sigmaInProof_2 K Γ fun _ => Unit) ht) :)
theorem optionEquivLeftEqZero (h : mvPolynomialInProof_2 Γ fun a => {u : Unit → ℂ | u () ∈ Z a}) (he : PrimrecPredEncCondition Γ e) (ht : matrixInProof_24 Γ t) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ c : Fin (e a + 1) → ℂ, (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ) := by
  have e1 := intermediateFieldBound K he
  refine nodeInProof K (fractionRingSubring K e1) (Φ := fun a c => (∀ k, c k ∈ Z a) ∧ t a ^ (e a + 1) = ∑ k, c k * t a ^ (k : ℕ)) fun Δ σ m c hc => ?_
  have y := fractionRingSubring K (oneLtValuation K m e1)
  have a := algebraicIndependentElim K y (Φ := fun b k => c b k ∈ Z (σ b)) fun Θ τ m' k hk => unitGtMvPolynomialMem K (Z := fun b => Z (σ (τ b))) (pS K (renameEqCoeff K m m') h) (pAImpl K m' hc hk)
  have b := smImpl K y (F := fun z => c z.1 z.2 * t (σ z.1) ^ (z.2 : ℕ)) (evalGtIdentity K hc (finrankEqSubmodule K (idealMvPolynomial_4 K (renameEqCoeff K m (sigmaInProof_2 K Δ _)) ht) (natStarIdentityGt K (morMatrixGt K Δ _))))
  exact analyticAtGtPolynomial K a (eq K (finrankEqSubmodule K (idealMvPolynomial_4 K m ht) (oneLtValuation K m e1)) b)
theorem pts [∀ a, Fintype (J a)] (y : PrimrecPrimrecRelCondition Γ J) (hN : PrimrecPredEncCondition Γ N) (G : ∀ a, J a → MvPolynomial (Fin (N a)) ℂ) (hG : TotalDegreeMatrixCondition (Γ.ixImpl J) fun z => G z.1 z.2) (R : Γ.α → ℂ → Prop)
    (hR : ∀ (Δ : EncArrTopEncData) (σ : Δ.α → Γ.α), EncPrimrecCondition Γ Δ σ → ∀ t, matrixInProof_24 Δ t → MatrixPderivGtNotAndCases Δ fun b => R (σ b) (t b)) : MatrixPderivGtNotAndCases Γ fun a => ∃ P P' : Matrix (Fin (N a)) (Fin (N a)) ℂ, P * P' = 1 ∧
      ∀ i, (∀ j, eval (P i) (G a j) = 0) ∧ ∀ j, R a (P i j) ∧ R a (P' i j) := by
  have v := fractionRingSubring K hN
  refine continuousAtGt (nodeInProof K (submoduleZMod_12 K v v) (Φ := fun a p => ∃ p' : Fin (N a) × Fin (N a) → ℂ, ∀ i, (∀ j, eval (fun l => p (i, l)) (G a j) = 0) ∧
    ∀ j, (∑ l, p (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R a (p (i, j)) ∧ R a (p' (i, j))) fun Δ σ m p hp => ?_) fun a =>
      ⟨fun ⟨P, P', e, h⟩ => ⟨fun u => P u.1 u.2, fun u => P' u.1 u.2, fun i => ⟨(h i).1, fun j => ⟨congrFun (congrFun e i) j, (h i).2 j⟩⟩⟩,
        fun ⟨p, p', h⟩ => ⟨.of fun i j => p (i, j), .of fun i j => p' (i, j), Matrix.ext fun i j => ((h i).2 j).1, fun i => ⟨(h i).1, fun j => ((h i).2 j).2⟩⟩⟩
  refine nodeInProof K (pYImpl K m (submoduleZMod_12 K v v)) (Φ := fun b p' => ∀ i, (∀ j, eval (fun l => p b (i, l)) (G (σ b) j) = 0) ∧
    ∀ j, (∑ l, p b (i, l) * p' (l, j) = if i = j then 1 else 0) ∧ R (σ b) (p b (i, j)) ∧ R (σ b) (p' (i, j))) fun Δ₁ σ₁ m₁ p' hp' => ?_
  have m1 := renameEqCoeff K m m₁
  refine algebraicIndependentElim K (pYImpl K m1 v) (Φ := fun b i => (∀ j, eval (fun l => p (σ₁ b) (i, l)) (G (σ (σ₁ b)) j) = 0) ∧
    ∀ j, (∑ l, p (σ₁ b) (i, l) * p' b (l, j) = if i = j then 1 else 0) ∧ R (σ (σ₁ b)) (p (σ₁ b) (i, j)) ∧ R (σ (σ₁ b)) (p' b (i, j))) fun Δ₂ σ₂ m₂ i hi => ?_
  have prodEqMul := renameEqCoeff K m1 m₂
  have row := valuationBound_28 K (pV K (renameEqCoeff K m₁ m₂) hp) hi
  have a := algebraicIndependentElim K (pYImpl K prodEqMul y) (Φ := fun b j => eval (fun l => p (σ₁ (σ₂ b)) (i b, l)) (G (σ (σ₁ (σ₂ b))) j) = 0) fun hGt_27 σ₃ m₃ j hj =>
    eq K (aevalEqEval K (pYImpl K (renameEqCoeff K prodEqMul m₃) v) (morMvPolynomialGt K G (renameEqCoeff K prodEqMul m₃) hG hj) (pV K m₃ row)) (tendstoAtTop K _)
  refine analyticAtGtPolynomial K a (algebraicIndependentElim K (pYImpl K prodEqMul v) (Φ := fun b j => (∑ l, p (σ₁ (σ₂ b)) (i b, l) * p' (σ₂ b) (l, j) = if i b = j then 1 else 0) ∧
    R (σ (σ₁ (σ₂ b))) (p (σ₁ (σ₂ b)) (i b, j)) ∧ R (σ (σ₁ (σ₂ b))) (p' (σ₂ b) (i b, j))) fun hGt_27 σ₃ m₃ j hj => ?_)
  have maxLeMaxRightMap := renameEqCoeff K prodEqMul m₃
  have w := sigmaInProof_2 K hGt_27 fun b => Fin (N (σ (σ₁ (σ₂ (σ₃ b)))))
  have b := smImpl K (pYImpl K maxLeMaxRightMap v) (F := fun z => p (σ₁ (σ₂ (σ₃ z.1))) (i (σ₃ z.1), z.2) * p' (σ₂ (σ₃ z.1)) (z.2, j z.1))
    (evalGtIdentity K (pV K m₃ row) (pAImpl K (renameEqCoeff K (renameEqCoeff K m₂ m₃) w) hp' (derivationSubmodule K (morMatrixGt K hGt_27 _) (sumInProof K w hj))))
  have i3Impl := sumInProof K m₃ hi
  have c := (K.matrixGtCoeff.1 hGt_27 _ _ (linearIndependentIff K hGt_27) (tendstoAtTop K hGt_27)).2.2.2.2.2 (fun b => i (σ₃ b) = j b) (contDiffAtInProof K i3Impl hj)
  exact analyticAtGtPolynomial K (eq K b c) (analyticAtGtPolynomial K (hR _ _ maxLeMaxRightMap _ (pAImpl K m₃ row hj)) (hR _ _ maxLeMaxRightMap _ (pAImpl K (renameEqCoeff K m₂ m₃) hp' (derivationSubmodule K i3Impl hj))))
end ProjectiveVarieties.E.ClosedConditionSubmoduleCondition
