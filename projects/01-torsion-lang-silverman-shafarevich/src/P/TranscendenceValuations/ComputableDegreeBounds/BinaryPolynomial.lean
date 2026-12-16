import P.ShafarevichVarieties.ComputableSearch.CoefficientNorm
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints.NatPairUnusedSectionVarsTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl LeadInlCarrier SubmonoidMatrixSubmoduleIdealData MvPolynomialSubmoduleSubgroupData arithmeticEqMvPolynomial factorialBound)

section uniformMordellCountSharpEqRoot
variable {ι : Type} [Fintype ι] {s r : ℕ} (n : ℕ) (y : ι → ℂ) (η : Fin s ⊕ Fin r → ℂ) (m : ℕ) (f : ℂ) (a : Fin n → ℂ) (η' q : Option (Fin r) → ℂ)
def subIff (A B : MvPolynomial (Option (Fin r)) ℂ) (i : Fin r) (v : Fin r → Fin r → ℂ) : Prop := q (some i) = 0 ∧
  (∀ j, ∃ v', SubmonoidMatrixSubmoduleIdealData n (Sum.elim a (η' ∘ some)) (η (.inr j)) (Sum.elim v' (v · j))) ∧ eval η' B = η' (some i) * eval η' A * f * (Matrix.of v).det ^ m
def BinaryPolynomialImpl : Prop := (∀ l, AlgImpl n y (a l)) ∧ (∀ o, AlgImpl n y (q o)) ∧ (∀ o, ValCondition n (Sum.elim a η) (η' o)) ∧ (∀ o, ValCondition n (Sum.elim a η') (η o)) ∧
  (∃ χ, subringMvPolynomial_2 n y χ ∧ Irreducible χ ∧ eval η' χ = 0 ∧ eval q χ = 0 ∧ eval q (pderiv none χ) ≠ 0) ∧
  ∃ A, subringMvPolynomial_2 n y A ∧ ∃ B, subringMvPolynomial_2 n y B ∧ eval q B ≠ 0 ∧ ∃ i v, subIff n η m f a η' q A B i v
theorem binaryPolynomialIff : (∃ a η' q, BinaryPolynomialImpl n y η m f a η' q) ↔ PbImpl n y η m f :=
  exists_congr fun _ => exists_congr fun _ => exists_congr fun _ =>
    ⟨fun ⟨h1, h2, h3, h4, ⟨χ, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩, A, isAdicCompleteIdeal_2, B, cBImpl, h5, i, v, h6Impl⟩ => ⟨χ, A, B, i, v, h1, fun o => ⟨h2 o, h3 o⟩, h4, c1, isAdicCompleteIdeal_2, cBImpl, c2, c3Impl, ofNatCond, ofNatCond_2, h5, h6Impl⟩,
      fun ⟨χ, A, B, i, v, h1, h2, h4, c1, isAdicCompleteIdeal_2, cBImpl, c2, c3Impl, ofNatCond, ofNatCond_2, h5, h6Impl⟩ =>
        ⟨h1, fun o => (h2 o).1, fun o => (h2 o).2, h4, ⟨χ, c1, c2, c3Impl, ofNatCond, ofNatCond_2⟩, A, isAdicCompleteIdeal_2, B, cBImpl, h5, i, v, h6Impl⟩⟩
end uniformMordellCountSharpEqRoot

structure polynomialInProof_4 (Γ : EncArrTopEncData) (n m s r : Γ.α → ℕ) (η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ) (f : Γ.α → ℂ) (c : ∀ a, Fin (n a) → ℂ) (η' q : ∀ a, Option (Fin (r a)) → ℂ) : Prop where
  hn : PrimrecPredEncCondition Γ n
  hm : PrimrecPredEncCondition Γ m
  hs : PrimrecPredEncCondition Γ s
  hr : PrimrecPredEncCondition Γ r
  hη : MatrixMvPolynomialCondition Γ η
  hf : matrixInProof_24 Γ f
  hc : MatrixMvPolynomialCondition Γ c
  existsCongr : MatrixMvPolynomialCondition Γ η'
  hq : MatrixMvPolynomialCondition Γ q

variable {Γ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] {n m s r : Γ.α → ℕ} {y : ∀ a, ι a → ℂ}
  {η : ∀ a, Fin (s a) ⊕ Fin (r a) → ℂ} {f : Γ.α → ℂ} {c : ∀ a, Fin (n a) → ℂ} {η' q : ∀ a, Option (Fin (r a)) → ℂ} (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem algMvPolynomialGt (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hn : PrimrecPredEncCondition Γ n) (hy : MatrixMvPolynomialCondition Γ y) {Φ : ∀ a, MvPolynomial (κ a) ℂ → Prop}
    (h : ∀ Δ σ, EncPrimrecCondition Γ Δ σ → ∀ P : ∀ z, MvPolynomial (κ (σ z)) ℂ, TotalDegreeMatrixCondition Δ P → MatrixPderivGtNotAndCases Δ fun z => Φ (σ z) (P z)) : MatrixPderivGtNotAndCases Γ fun a => ∃ P, subringMvPolynomial_2 (n a) (y a) P ∧ Φ a P := by
  have w := smoothHypersurfacesEffectiveFormGt_4 K (smoothHypersurfacesEffectiveFormGt_2 K t') hn
  refine continuousAtGt (existsIsNoetherianNoetherian K w (Φ := fun a x => (∀ l, AlgImpl (n a) (y a) (x l)) ∧ Φ a (mvPolynomialInProof_42 x)) fun Δ σ μ x hx => ?_)
    fun _ => ⟨fun ⟨x, h1, h2⟩ => ⟨_, ⟨x, h1, rfl⟩, h2⟩, fun ⟨_, ⟨x, h1, e⟩, h2⟩ => ⟨x, h1, e ▸ h2⟩⟩
  have t₁ := idealSpan_4 K μ t
  have t₂ := idealSpan_4 K μ t'
  have w₁ := idealSpan_4 K μ w
  have n₁ := oneLtValuation K μ hn
  have y₁ := comapIffValuation_3 K μ hy
  have a1 := algGt K t₁ w₁ n₁ y₁ hx
  have p := mvPolynomialGt_12 K t₂ n₁ hx
  have a2 := h Δ σ μ _ p
  exact (analyticAtGtPolynomial K a1 a2 :)

variable (D : polynomialInProof_4 Γ n m s r η f c η' q)
include D
theorem polynomialGt_4 {Δ : EncArrTopEncData} {σ : Δ.α → Γ.α} (μ : EncPrimrecCondition Γ Δ σ) : polynomialInProof_4 Δ (fun z => n (σ z)) (fun z => m (σ z)) (fun z => s (σ z)) (fun z => r (σ z)) (fun z => η (σ z))
    (fun z => f (σ z)) (fun z => c (σ z)) (fun z => η' (σ z)) fun z => q (σ z) :=
  ⟨(oneLtValuation K μ D.hn :), (oneLtValuation K μ D.hm :), (oneLtValuation K μ D.hs :), (oneLtValuation K μ D.hr :), (comapIffValuation_3 K μ D.hη :), (matrixGtEval K μ D.hf :), (comapIffValuation_3 K μ D.hc :), (comapIffValuation_3 K μ D.existsCongr :), (comapIffValuation_3 K μ D.hq :)⟩
theorem subIffGt_3 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : TotalDegreeMatrixCondition Γ A) (hB : TotalDegreeMatrixCondition Γ B) {i : ∀ a, Fin (r a)} (hi : Dt Γ i) {v : ∀ a, Fin (r a) → Fin (r a) → ℂ} (hvImpl : PrimrecConstCondition Γ v) :
    MatrixPderivGtNotAndCases Γ fun a => subIff (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) (i a) (v a) := by
  have yr := smoothHypersurfacesEffectiveFormGt K D.hr
  have dimForAllData := smoothHypersurfacesEffectiveFormGt K D.hn
  have yo := smoothHypersurfacesEffectiveFormGt_2 K yr
  have spanUniv_3 := smImpl K dimForAllData yr
  have siImpl := matrixSubmoduleZModGt K hi
  have a1 := tendstoGtAtTop_2 K (matrixGt_18 K D.hq siImpl)
  have z := analyticAtIdentity K dimForAllData D.hc (matrixGtMatrixGt K D.existsCongr)
  have e := inrGt_3 K D.hη
  have hv' : MatrixMvPolynomialCondition Γ fun a (p : Fin (r a) × Fin (r a)) => v a p.1 p.2 := hvImpl
  have a2 : MatrixPderivGtNotAndCases Γ fun a => ∀ j, ∃ v', SubmonoidMatrixSubmoduleIdealData (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j)) :=
    natNonnegativeGt K yr (Φ := fun a j => ∃ v', SubmonoidMatrixSubmoduleIdealData (n a) (Sum.elim (c a) (η' a ∘ some)) (η a (.inr j)) (Sum.elim v' (v a · j))) fun Δ σ μ j hj => by
      have n₁ := idealSpan_4 K μ dimForAllData
      refine existsIsNoetherianNoetherian K n₁ (Φ := fun w v' => SubmonoidMatrixSubmoduleIdealData (n (σ w)) (Sum.elim (c (σ w)) (η' (σ w) ∘ some)) (η (σ w) (.inr (j w))) (Sum.elim v' (v (σ w) · (j w)))) fun Θ θ μ' v' hx => ?_
      have M := renameEqCoeff K μ μ'
      have s₂ := idealSpan_4 K M spanUniv_3
      have y₂ := idealSpan_4 K M dimForAllData
      have n₂ := oneLtValuation K M D.hn
      have z₂ := comapIffValuation_3 K M z
      have j₂ := morMatrixGt_2 K μ' hj
      have e₂ := matrixGt_9 K M e j₂
      have v₂ := comapIffValuation_3 K M hv'
      have v₃ := numGtMatrixGtGt K v₂ j₂
      have hExistsCongr := analyticAtIdentity K y₂ hx v₃
      have a := elimGtElimGt K s₂ n₂ z₂ e₂ hExistsCongr
      exact a
  have d := (SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 K).2.2.2 Γ r (fun a p => v a p.1 p.2) D.hr hv'
  have a3 := matrixGt_16 K (mvPolynomialInProof_124 K yo hB D.existsCongr) (measureUnitAddTorus K (measureUnitAddTorus K (measureUnitAddTorus K (matrixGt_18 K D.existsCongr siImpl) (mvPolynomialInProof_124 K yo hA D.existsCongr)) D.hf) (matrixGtPow K d D.hm))
  have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 a3)
  exact a
theorem subIffGt_2 {A B : ∀ a, MvPolynomial (Option (Fin (r a))) ℂ} (hA : TotalDegreeMatrixCondition Γ A) (hB : TotalDegreeMatrixCondition Γ B) :
    MatrixPderivGtNotAndCases Γ fun a => ∃ i v, subIff (n a) (η a) (m a) (f a) (c a) (η' a) (q a) (A a) (B a) i v := by
  have yr := smoothHypersurfacesEffectiveFormGt K D.hr
  refine nonnegativeNotForallNotGt K yr fun Δ σ μ i hi => ?_
  have y₁ := idealSpan_4 K μ yr
  refine injectiveIdentity_4 K y₁ y₁ fun Θ θ μ' v hvImpl => ?_
  have M := renameEqCoeff K μ μ'
  have D' := polynomialGt_4 K D M
  have A' := pyImpl K M hA
  have B' := pyImpl K M hB
  have i' := morMatrixGt_2 K μ' hi
  have a := subIffGt_3 K D' A' B' i' hvImpl
  exact a
theorem binaryPolynomialGt_2 (t : PrimrecPrimrecRelCondition Γ ι) (hy : MatrixMvPolynomialCondition Γ y) : MatrixPderivGtNotAndCases Γ fun a => BinaryPolynomialImpl (n a) (y a) (η a) (m a) (f a) (c a) (η' a) (q a) := by
  have yr := smoothHypersurfacesEffectiveFormGt K D.hr
  have dimForAllData := smoothHypersurfacesEffectiveFormGt K D.hn
  have yo := smoothHypersurfacesEffectiveFormGt_2 K yr
  have ye := smImpl K (smoothHypersurfacesEffectiveFormGt K D.hs) yr
  have a1 := algGt K t dimForAllData D.hn hy D.hc
  have a2 := algGt K t yo D.hn hy D.hq
  have a3 := idealSpanMatrixGtGt K (smImpl K dimForAllData ye) yo D.hn (analyticAtIdentity K dimForAllData D.hc D.hη) D.existsCongr
  have a4Impl := idealSpanMatrixGtGt K (smImpl K dimForAllData yo) ye D.hn (analyticAtIdentity K dimForAllData D.hc D.existsCongr) D.hη
  have ackBound_2 := algMvPolynomialGt K t yo D.hn hy (Φ := fun a χ => Irreducible χ ∧ eval (η' a) χ = 0 ∧ eval (q a) χ = 0 ∧ eval (q a) (pderiv none χ) ≠ 0) fun Δ σ μ χ hχ => by
    have D' := polynomialGt_4 K D μ
    have o := idealSpan_4 K μ yo
    have b1Impl := ((K.mNePolynomial Δ _ o).2 χ hχ).2.2
    have b2Impl := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K o hχ D'.existsCongr)
    have b3Impl := tendstoGtAtTop_2 K (mvPolynomialInProof_124 K o hχ D'.hq)
    have d := pderivGt_4 K o hχ (matrixGt_29 K (Γ := Δ) (ι := fun z => Fin (r (σ z))))
    have b4Impl := nonnegativeInProof K (tendstoGtAtTop_2 K (mvPolynomialInProof_124 K o d D'.hq))
    have a := analyticAtGtPolynomial K b1Impl (analyticAtGtPolynomial K b2Impl (analyticAtGtPolynomial K b3Impl b4Impl))
    exact a
  have ackBound_3 := algMvPolynomialGt K t yo D.hn hy (Φ := fun a A => ∃ B, subringMvPolynomial_2 (n a) (y a) B ∧ eval (q a) B ≠ 0 ∧ ∃ i v, subIff (n a) (η a) (m a) (f a) (c a) (η' a) (q a) A B i v) fun Δ σ μ A hA => by
    have t₁ := idealSpan_4 K μ t
    have o₁ := idealSpan_4 K μ yo
    have n₁ := oneLtValuation K μ D.hn
    have y₁ := comapIffValuation_3 K μ hy
    have a := algMvPolynomialGt K t₁ o₁ n₁ y₁ (Φ := fun z B => eval (q (σ z)) B ≠ 0 ∧
      ∃ i v, subIff (n (σ z)) (η (σ z)) (m (σ z)) (f (σ z)) (c (σ z)) (η' (σ z)) (q (σ z)) (A z) B i v) fun Θ θ μ' B hB => by
      have M := renameEqCoeff K μ μ'
      have D' := polynomialGt_4 K D M
      have o := idealSpan_4 K M yo
      have A' := pyImpl K μ' hA
      have b1Impl := nonnegativeInProof K (tendstoGtAtTop_2 K (mvPolynomialInProof_124 K o hB D'.hq))
      have b2Impl := subIffGt_2 K D' A' hB
      have a := analyticAtGtPolynomial K b1Impl b2Impl
      exact a
    exact a
  have a := analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 (analyticAtGtPolynomial K a3 (analyticAtGtPolynomial K a4Impl (analyticAtGtPolynomial K ackBound_2 ackBound_3))))
  exact a
omit D in
theorem idealSpanGt_2 (t : PrimrecPrimrecRelCondition Γ ι) (hn : PrimrecPredEncCondition Γ n) (hm : PrimrecPredEncCondition Γ m) (hs : PrimrecPredEncCondition Γ s) (hr : PrimrecPredEncCondition Γ r) (hy : MatrixMvPolynomialCondition Γ y) (hη : MatrixMvPolynomialCondition Γ η) (hf : matrixInProof_24 Γ f) :
    MatrixPderivGtNotAndCases Γ fun a => PbImpl (n a) (y a) (η a) (m a) (f a) := by
  have dimForAllData := smoothHypersurfacesEffectiveFormGt K hn
  have yo := smoothHypersurfacesEffectiveFormGt_2 K (smoothHypersurfacesEffectiveFormGt K hr)
  refine continuousAtGt ?_ fun a => binaryPolynomialIff (n a) (y a) (η a) (m a) (f a)
  refine existsIsNoetherianNoetherian K dimForAllData fun Δ₁ σ₁ m₁ c hc => ?_
  have o₁ := idealSpan_4 K m₁ yo
  refine existsIsNoetherianNoetherian K o₁ fun Δ₂ σ₂ m₂ η' existsCongr => ?_
  have o₂ := idealSpan_4 K m₂ o₁
  refine existsIsNoetherianNoetherian K o₂ fun Δ σ m₃ q hq => ?_
  have M₂ := renameEqCoeff K m₂ m₃
  have M := renameEqCoeff K m₁ M₂
  have t' := idealSpan_4 K M t
  have y' := comapIffValuation_3 K M hy
  have D : polynomialInProof_4 Δ (fun z => n (σ₁ (σ₂ (σ z)))) (fun z => m (σ₁ (σ₂ (σ z)))) (fun z => s (σ₁ (σ₂ (σ z)))) (fun z => r (σ₁ (σ₂ (σ z)))) (fun z => η (σ₁ (σ₂ (σ z))))
      (fun z => f (σ₁ (σ₂ (σ z)))) (fun z => c (σ₂ (σ z))) (fun z => η' (σ z)) q :=
    ⟨(oneLtValuation K M hn :), (oneLtValuation K M hm :), (oneLtValuation K M hs :), (oneLtValuation K M hr :), (comapIffValuation_3 K M hη :), (matrixGtEval K M hf :), (comapIffValuation_3 K M₂ hc :), (comapIffValuation_3 K m₃ existsCongr :), hq⟩
  have a := binaryPolynomialGt_2 K D t' y'
  exact a
end UniformPoints.NatPairUnusedSectionVarsTheory

theorem UniformPoints.NatPairUnusedSectionVarsTheory.uniformPointsMatrixCondition_2 (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : UniformPoints.MatrixCondition_53 := fun _ _ _ _ t _ _ _ _ _ _ _ hn hm hs hr hy hη hf => UniformPoints.NatPairUnusedSectionVarsTheory.idealSpanGt_2 evalEqPow t hn hm hs hr hy hη hf
