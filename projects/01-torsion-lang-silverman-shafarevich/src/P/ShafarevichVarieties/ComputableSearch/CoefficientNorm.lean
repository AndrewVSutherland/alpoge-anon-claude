import P.TranscendenceValuations.ComputableDegreeBounds.PreIrreducible
import P.ShafarevichVarieties.ComputableHeightBounds.MPderiv
import P.ShafarevichVarieties.ComputableSearch.VandermondeHp
import P.ShafarevichVarieties.ComputableSearch.ValHh
import P.ShafarevichVarieties.ComputableSearch.IncludeElim
set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace UniformPoints.NatPairUnusedSectionVarsTheory
open MvPolynomial EffectiveDefinability.subalgebraInProof_5 SmoothHypersurfaces.EffectiveFormImpl.BddSigmaTheory
open SmoothHypersurfaces.EffectiveFormImpl (ValCondition AlgImpl LeadInlCarrier SubmonoidMatrixSubmoduleIdealData MvPolynomialSubmoduleSubgroupData arithmeticEqMvPolynomial factorialBound)

def TendstoFilterCondition {p c : ℕ} (b m : ℕ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) (v : Fin c → Fin p → Fin p → ℂ) : Prop :=
  (∀ j, arithmeticEqMvPolynomial (u j) (v j) ≠ 0 ∧ ∀ i, SubmonoidMatrixSubmoduleIdealData b τ (u j i) fun a => v j a i) ∧ MvPolynomialSubmoduleSubgroupData b (fun _ : Unit => (0 : ℂ)) (fun j => factorialBound (arithmeticEqMvPolynomial (u j) (v j) ^ m / f) τ (u j) 1) fun _ _ => 0
def coefficientNormImpl {ι : Type} [Fintype ι] {p c : ℕ} (E b n m : ℕ) (y : ι → ℂ) (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ) : Prop :=
  IsOpenIsConnectedCondition E b m τ u f ∧ ValCondition n y f ∧ ∀ i, ValCondition n y (τ i) ∧ ∀ j, ValCondition n y (u j i)
theorem coefficientNormIffAddSubgroup {ι : Type} [Fintype ι] (E b n : ℕ) (y : ι → ℂ) :
    (∃ m ≤ b, ∃ p ≤ b, ∃ c ≤ b, ∃ (τ : Fin p → ℂ) (u : Fin c → Fin p → ℂ) (f : ℂ), coefficientNormImpl E b n m y τ u f) ↔ addSubgroupInProof E b n y :=
  ⟨fun ⟨m, _, p, _, c, _, h⟩ => ⟨m, p, c, h⟩, fun ⟨m, p, c, τ, u, f, h⟩ => ⟨m, h.1.2.2.2.1, p, h.1.2.1, c, h.1.2.2.1, τ, u, f, h⟩⟩

variable {Γ : EncArrTopEncData} {ι κ : Γ.α → Type} [∀ a, subalgebraEnd_2 (ι a)] [∀ a, subalgebraEnd_2 (κ a)] {E b n m p c : Γ.α → ℕ} {f g : Γ.α → ℂ} (K : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData)
include K
theorem matrixGt_50 : matrixInProof_24 Γ fun _ => (0 : ℂ) := matrixInProof_199 (K.matrixGtCoeff.2.1 Γ (fun _ => 0) (supportEqUpdate (0 : ℤ))) fun _ => Int.cast_zero
theorem matrixGtMatrixGt_2 : MatrixMvPolynomialCondition Γ fun a (_ : ι a) => (0 : ℂ) := matrixGt_50 K
theorem matrixGt_42 (hf : matrixInProof_24 Γ f) (hg : matrixInProof_24 Γ g) : matrixInProof_24 Γ fun a => f a / g a := SmoothHypersurfaces.EffectiveFormImpl.matrixCondition_7.natDegreeBound (SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 K) hf hg
theorem succLeIffNumGtLt (h : PrimrecPredEncCondition Γ n) : MatrixPderivGtNotAndCases Γ fun a => 0 < n a := continuousAtGt (le K (coeffEqSupport 1) h) fun _ => Nat.succ_le_iff
theorem numGtMatrixGtGt {x : ∀ a, ι a × κ a → ℂ} (h : MatrixMvPolynomialCondition Γ x) {j : ∀ a, κ a} (hj : Dt Γ j) : MatrixMvPolynomialCondition Γ fun a l => x a (l, j a) :=
  mvPolynomialMorGt K (x := fun a l => x a (l, j a)) fun Δ σ μ l hl => by
    have j' := morMatrixGt_2 K μ hj
    have q := numGt K hl j'
    exact (matrixGt_9 K μ h q :)
theorem matrixGtMatrixGt {x : ∀ a, Option (ι a) → ℂ} (h : MatrixMvPolynomialCondition Γ x) : MatrixMvPolynomialCondition Γ fun a => x a ∘ some :=
  mvPolynomialMorGt K (x := fun a => x a ∘ some) fun Δ σ μ l hl => by
    have q := matrixSubmoduleZModGt K hl
    have a := matrixGt_9 K μ h q
    exact a
theorem matrixGt_92 (hp : PrimrecPredEncCondition Γ p) {u : ∀ a, Fin (p a) → ℂ} (hu : MatrixMvPolynomialCondition Γ u) {x : ∀ a, Fin (p a) × Fin (p a) → ℂ} (hx : MatrixMvPolynomialCondition Γ x) : matrixInProof_24 Γ fun a => arithmeticEqMvPolynomial (u a) fun l i => x a (l, i) :=
  SmoothHypersurfaces.EffectiveFormImpl.matrixCondition_7.valuationLeOne_11 K (SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 K) (v := fun a l i => x a (l, i)) hp hu hx
section
variable [∀ a, Fintype (ι a)] [∀ a, Fintype (κ a)] (t : PrimrecPrimrecRelCondition Γ ι) (t' : PrimrecPrimrecRelCondition Γ κ) (hn : PrimrecPredEncCondition Γ n) {y : ∀ a, ι a → ℂ} (hy : MatrixMvPolynomialCondition Γ y) {x : ∀ a, κ a → ℂ} (hx : MatrixMvPolynomialCondition Γ x)
include t t' hn hy hx
theorem algGt : MatrixPderivGtNotAndCases Γ fun a => ∀ w, AlgImpl (n a) (y a) (x a w) :=
  natNonnegativeGt K t' (Φ := fun a w => AlgImpl (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := idealSpan_4 K μ t
    have n₁ := oneLtValuation K μ hn
    have y₁ := comapIffValuation_3 K μ hy
    have v := matrixGt_9 K μ hx hw
    exact (isAlgebraicInProof_14 K t₁ n₁ y₁ v :)
theorem idealSpanMatrixGtGt : MatrixPderivGtNotAndCases Γ fun a => ∀ w, ValCondition (n a) (y a) (x a w) :=
  natNonnegativeGt K t' (Φ := fun a w => ValCondition (n a) (y a) (x a w)) fun Δ σ μ w hw => by
    have t₁ := idealSpan_4 K μ t
    have n₁ := oneLtValuation K μ hn
    have y₁ := comapIffValuation_3 K μ hy
    have v := matrixGt_9 K μ hx hw
    exact (valIdealSpanGt K t₁ n₁ y₁ v :)
end

section
variable (hb : PrimrecPredEncCondition Γ b) (hm : PrimrecPredEncCondition Γ m) (hp : PrimrecPredEncCondition Γ p) (hc : PrimrecPredEncCondition Γ c) {τ : ∀ a, Fin (p a) → ℂ} (hτ : MatrixMvPolynomialCondition Γ τ) {u : ∀ a, Fin (c a) → Fin (p a) → ℂ} (hu : PrimrecConstCondition Γ u) (hf : matrixInProof_24 Γ f)
include hb hm hp hc hτ hu hf
theorem pointSubmoduleGt_2 {x : ∀ a, Fin (c a) → Fin (p a) × Fin (p a) → ℂ} (hx : PrimrecConstCondition Γ x) : MatrixPderivGtNotAndCases Γ fun a => TendstoFilterCondition (b a) (m a) (τ a) (u a) (f a) fun j l i => x a j (l, i) := by
  have yp := smoothHypersurfacesEffectiveFormGt K hp
  have pointSubmodule_2 := smoothHypersurfacesEffectiveFormGt K hc
  have J : MatrixMvPolynomialCondition Γ fun a j => arithmeticEqMvPolynomial (u a j) fun l i => x a j (l, i) :=
    mvPolynomialMorGt K (x := fun a j => arithmeticEqMvPolynomial (u a j) fun l i => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := oneLtValuation K μ hp
      have u₁ := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K μ hu) hj
      have x₁ := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K μ hx) hj
      exact (matrixGt_92 K p₁ u₁ x₁ :)
  have a1 : MatrixPderivGtNotAndCases Γ fun a => ∀ j, (arithmeticEqMvPolynomial (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (u a j i) fun l => x a j (l, i) :=
    natNonnegativeGt K pointSubmodule_2 (Φ := fun a j => (arithmeticEqMvPolynomial (u a j) fun l i => x a j (l, i)) ≠ 0 ∧ ∀ i, SubmonoidMatrixSubmoduleIdealData (b a) (τ a) (u a j i) fun l => x a j (l, i)) fun Δ σ μ j hj => by
      have p₁ := idealSpan_4 K μ yp
      have u₁ := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K μ hu) hj
      have x₁ := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K μ hx) hj
      have b1Impl := nonnegativeInProof K (tendstoGtAtTop_2 K (matrixGt_9 K μ J hj))
      have b2Impl : MatrixPderivGtNotAndCases Δ fun z => ∀ i, SubmonoidMatrixSubmoduleIdealData (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i) :=
        natNonnegativeGt K p₁ (Φ := fun z i => SubmonoidMatrixSubmoduleIdealData (b (σ z)) (τ (σ z)) (u (σ z) (j z) i) fun l => x (σ z) (j z) (l, i)) fun Θ θ μ' i hi => by
          have M := renameEqCoeff K μ μ'
          have p₂ := idealSpan_4 K M yp
          have b₂ := oneLtValuation K M hb
          have τ₂ := comapIffValuation_3 K M hτ
          have lamSubmodule := matrixGt_9 K μ' u₁ hi
          have x₂ := comapIffValuation_3 K μ' x₁
          have x₃ := numGtMatrixGtGt K x₂ hi
          exact (elimGtElimGt K p₂ b₂ τ₂ lamSubmodule x₃ :)
      exact (analyticAtGtPolynomial K b1Impl b2Impl :)
  have yb := smImpl K (smoothHypersurfacesEffectiveFormGt_2 K yp) (smoothHypersurfacesEffectiveFormGt_2 K (smImpl K yp yp))
  have B : MatrixMvPolynomialCondition Γ fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      factorialBound ((arithmeticEqMvPolynomial (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2 :=
    mvPolynomialMorGt K (x := fun a (q : Fin (c a) × (Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a)))) =>
      factorialBound ((arithmeticEqMvPolynomial (u a q.1) fun l i => x a q.1 (l, i)) ^ m a / f a) (τ a) (u a q.1) 1 q.2) fun Δ σ μ q hq => by
      have d := (iffNumGt_2 K).1 hq
      have p₁ := oneLtValuation K μ hp
      have m₁ := oneLtValuation K μ hm
      have f₁ := matrixGtEval K μ hf
      have τ₁ := comapIffValuation_3 K μ hτ
      have u₁ := unfoldMatrixGtGt K (unfoldMatrixGtGt_2 K μ hu) d.1
      have j₁ := matrixGt_9 K μ J d.1
      have s := matrixGt_42 K (matrixGtPow K j₁ m₁) f₁
      have w := SmoothHypersurfaces.EffectiveFormImpl.matrixCondition_7.factorialBoundIdentity K (SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 K) p₁ s τ₁ u₁ (matrixGt_37 K)
      have a := matrixGt_18 K w d.2
      exact a
  have a2 := SmoothHypersurfaces.EffectiveFormImpl.hhValMap K (SmoothHypersurfaces.EffectiveFormImpl.smoothHypersurfacesEffectiveForm_5 K) (q1Impl K) Γ (fun _ => Unit) (detNeAlgebraMap K) (fun a => Option (Fin (p a)) ⊕ Option (Fin (p a) ⊕ Fin (p a))) b c (fun _ _ => 0)
    (fun a j => factorialBound ((arithmeticEqMvPolynomial (u a j) fun l i => x a j (l, i)) ^ m a / f a) (τ a) (u a j) 1) (fun _ _ _ => 0) yb hb hc (matrixGt_50 K) B (matrixGt_50 K)
  have a := analyticAtGtPolynomial K a1 a2
  exact a
theorem pointSubmoduleNonnegativeGt (hE : PrimrecPredEncCondition Γ E) : MatrixPderivGtNotAndCases Γ fun a => IsOpenIsConnectedCondition (E a) (b a) (m a) (τ a) (u a) (f a) := by
  have yp := smoothHypersurfacesEffectiveFormGt K hp
  have pointSubmodule_2 := smoothHypersurfacesEffectiveFormGt K hc
  have a1 : MatrixPderivGtNotAndCases Γ fun a => ∀ i, τ a i ≠ 0 := natNonnegativeGt K yp (Φ := fun a i => τ a i ≠ 0) fun Δ σ μ i hi => (nonnegativeInProof K (tendstoGtAtTop_2 K (matrixGt_9 K μ hτ hi)) :)
  have a2 : MatrixPderivGtNotAndCases Γ fun a => ∃ v, TendstoFilterCondition (b a) (m a) (τ a) (u a) (f a) v := by
    refine continuousAtGt (injectiveIdentity_4 K (smoothHypersurfacesEffectiveFormGt_3 K yp yp) pointSubmodule_2 (Φ := fun a x => TendstoFilterCondition (b a) (m a) (τ a) (u a) (f a) fun j l i => x j (l, i)) fun Δ σ μ x hx => ?_)
      fun _ => ⟨fun ⟨_, h⟩ => ⟨_, h⟩, fun ⟨v, h⟩ => ⟨fun j q => v j q.1 q.2, h⟩⟩
    have b₁ := oneLtValuation K μ hb
    have m₁ := oneLtValuation K μ hm
    have p₁ := oneLtValuation K μ hp
    have c₁ := oneLtValuation K μ hc
    have τ₁ := comapIffValuation_3 K μ hτ
    have u₁ := unfoldMatrixGtGt_2 K μ hu
    have f₁ := matrixGtEval K μ hf
    have a := pointSubmoduleGt_2 K b₁ m₁ p₁ c₁ τ₁ u₁ f₁ hx
    exact a
  have a := analyticAtGtPolynomial K (succLeIffNumGtLt K hp) (analyticAtGtPolynomial K (le K hp hb) (analyticAtGtPolynomial K (le K hc hb) (analyticAtGtPolynomial K (le K hm hb) (analyticAtGtPolynomial K (nonnegativeSubmoduleGtGt K yp hE hτ) (analyticAtGtPolynomial K (nonnegativeInProof K (tendstoGtAtTop_2 K hf)) (analyticAtGtPolynomial K a1 a2))))))
  exact a
theorem coefficientNormGt [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) (hE : PrimrecPredEncCondition Γ E) (hn : PrimrecPredEncCondition Γ n) {y : ∀ a, ι a → ℂ} (hy : MatrixMvPolynomialCondition Γ y) :
    MatrixPderivGtNotAndCases Γ fun a => coefficientNormImpl (E a) (b a) (n a) (m a) (y a) (τ a) (u a) (f a) := by
  have yp := smoothHypersurfacesEffectiveFormGt K hp
  have hMulEqZero_12 := smoothHypersurfacesEffectiveFormGt_3 K (smoothHypersurfacesEffectiveFormGt K hc) yp
  have a1 := pointSubmoduleNonnegativeGt K hb hm hp hc hτ hu hf hE
  have a2 := valIdealSpanGt K t hn hy hf
  have a3 := idealSpanMatrixGtGt K t yp hn hy hτ
  have a4Impl := idealSpanMatrixGtGt K t hMulEqZero_12 hn hy (x := fun a q => u a q.1 q.2) hu
  exact continuousAtGt (analyticAtGtPolynomial K a1 (analyticAtGtPolynomial K a2 (analyticAtGtPolynomial K a3 a4Impl))) fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h i => ⟨h.1 i, fun j => h.2 (j, i)⟩, fun h => ⟨fun i => (h i).1, fun q => (h q.2).2 q.1⟩⟩
end

theorem addSubgroupGt_2 [∀ a, Fintype (ι a)] (t : PrimrecPrimrecRelCondition Γ ι) (hE : PrimrecPredEncCondition Γ E) (hb : PrimrecPredEncCondition Γ b) (hn : PrimrecPredEncCondition Γ n) {y : ∀ a, ι a → ℂ} (hy : MatrixMvPolynomialCondition Γ y) :
    MatrixPderivGtNotAndCases Γ fun a => addSubgroupInProof (E a) (b a) (n a) (y a) := by
  refine continuousAtGt ?_ fun a => coefficientNormIffAddSubgroup (E a) (b a) (n a) (y a)
  refine traceBound K hb fun Δ₁ σ₁ m₁ m hm => ?_
  have b₁ := oneLtValuation K m₁ hb
  refine traceBound K b₁ fun Δ₂ σ₂ m₂ p hp => ?_
  have b₂ := oneLtValuation K m₂ b₁
  refine traceBound K b₂ fun hGt_27 σ₃ m₃ c hc => ?_
  have p₃ := oneLtValuation K m₃ hp
  have y₃ := smoothHypersurfacesEffectiveFormGt K p₃
  refine existsIsNoetherianNoetherian K y₃ fun hGt_48 σ₄ m₄ τ hτ => ?_
  have y₄ := idealSpan_4 K m₄ y₃
  have c₄ := idealSpan_4 K m₄ (smoothHypersurfacesEffectiveFormGt K hc)
  refine injectiveIdentity_4 K y₄ c₄ fun hGt_41 σ₅ hMaxEqLeTrans u hu => ?_
  refine matrixGtAGtGt K fun Δ σ hAevalIdentityIdentity f hf => ?_
  have M₅ := renameEqCoeff K hMaxEqLeTrans hAevalIdentityIdentity
  have M₄ := renameEqCoeff K m₄ M₅
  have M₃ := renameEqCoeff K m₃ M₄
  have M₂ := renameEqCoeff K m₂ M₃
  have M := renameEqCoeff K m₁ M₂
  have b' := oneLtValuation K M hb
  have m' := oneLtValuation K M₂ hm
  have p' := oneLtValuation K M₃ hp
  have c' := oneLtValuation K M₄ hc
  have τ' := comapIffValuation_3 K M₅ hτ
  have u' := unfoldMatrixGtGt_2 K hAevalIdentityIdentity hu
  have t' := idealSpan_4 K M t
  have E' := oneLtValuation K M hE
  have n' := oneLtValuation K M hn
  have y' := comapIffValuation_3 K M hy
  have a := coefficientNormGt K b' m' p' c' τ' u' hf t' E' n' y'
  exact a
end UniformPoints.NatPairUnusedSectionVarsTheory

theorem UniformPoints.NatPairUnusedSectionVarsTheory.uniformPoints_40 (evalEqPow : EffectiveDefinability.subalgebraInProof_5.SchemeBranchSmoothCurveIntegralData) : UniformPoints.GeneralPositionLangCondition := fun _ _ _ _ t _ _ _ _ hE hb hn hy => UniformPoints.NatPairUnusedSectionVarsTheory.addSubgroupGt_2 evalEqPow t hE hb hn hy
